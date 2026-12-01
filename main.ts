// Rubik's cube solver — two-phase (Kociemba) solver, authored from the brief.
// Deterministic: no wall-clock reads, no randomness.
// Usage: node --experimental-strip-types main.ts
//   MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR (default /input /output)
import * as fs from "node:fs";
import * as path from "node:path";

const MOVE_NAMES = ["U","U2","U'","R","R2","R'","F","F2","F'","D","D2","D'","L","L2","L'","B","B2","B'"];
const FACE_OF = [0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5];
function oppFace(f: number): number { return (f + 3) % 6; }

// ---- quarter-turn move tables (cubejs convention) ----
const QCP: number[][] = [
  [3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],
  [0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const QCO: number[][] = [
  [0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],
  [0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const QEP: number[][] = [
  [3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],
  [0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const QEO: number[][] = [
  [0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];

// ---- 18-move tables ----
const mCp = new Uint8Array(18 * 8);
const mCo = new Uint8Array(18 * 8);
const mEp = new Uint8Array(18 * 12);
const mEo = new Uint8Array(18 * 12);
{
  for (let f = 0; f < 6; f++) {
    let cp = [0,1,2,3,4,5,6,7];
    let co = [0,0,0,0,0,0,0,0];
    let ep = [0,1,2,3,4,5,6,7,8,9,10,11];
    let eo = [0,0,0,0,0,0,0,0,0,0,0,0];
    for (let p = 0; p < 3; p++) {
      const ncp = new Array(8); const nco = new Array(8);
      const nep = new Array(12); const neo = new Array(12);
      for (let i = 0; i < 8; i++) { ncp[i] = cp[QCP[f][i]]; nco[i] = (co[QCP[f][i]] + QCO[f][i]) % 3; }
      for (let i = 0; i < 12; i++) { nep[i] = ep[QEP[f][i]]; neo[i] = (eo[QEP[f][i]] + QEO[f][i]) % 2; }
      cp = ncp; co = nco; ep = nep; eo = neo;
      const m = f * 3 + p;
      for (let i = 0; i < 8; i++) { mCp[m * 8 + i] = cp[i]; mCo[m * 8 + i] = co[i]; }
      for (let i = 0; i < 12; i++) { mEp[m * 12 + i] = ep[i]; mEo[m * 12 + i] = eo[i]; }
    }
  }
}
function applyMoveNew(cp: number[], co: number[], ep: number[], eo: number[], m: number): number[][] {
  const ncp = new Array(8); const nco = new Array(8);
  const nep = new Array(12); const neo = new Array(12);
  const b8 = m * 8, b12 = m * 12;
  for (let i = 0; i < 8; i++) { ncp[i] = cp[mCp[b8 + i]]; nco[i] = (co[mCp[b8 + i]] + mCo[b8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[mEp[b12 + i]]; neo[i] = (eo[mEp[b12 + i]] + mEo[b12 + i]) % 2; }
  return [ncp, nco, nep, neo];
}
function applySeq(cp: number[], co: number[], ep: number[], eo: number[], moves: number[]): number[][] {
  let s: number[][] = [cp, co, ep, eo];
  for (const m of moves) s = applyMoveNew(s[0], s[1], s[2], s[3], m);
  return s;
}
function isSolved(cp: number[], co: number[], ep: number[], eo: number[]): boolean {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ---- parser / unparser ----
const CT: number[][] = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const ET: number[][] = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC = ["URF","UFL","ULB","UBR","DFR","DLF","DBL","DRB"];
const EC = ["UR","UF","UL","UB","DR","DF","DL","DB","FR","FL","BL","BR"];
function parseCube(s: string): number[][] | null {
  if (s.length !== 54) return null;
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const t = CT[i];
    let ori = -1;
    for (let k = 0; k < 3; k++) { const c = s[t[k]]; if (c === "U" || c === "D") { ori = k; break; } }
    if (ori < 0) return null;
    let cols = "";
    for (let j = 0; j < 3; j++) cols += s[t[(ori + j) % 3]];
    const piece = CC.indexOf(cols);
    if (piece < 0) return null;
    cp[i] = piece; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[ET[i][0]], b = s[ET[i][1]];
    let idx = EC.indexOf(a + b);
    if (idx >= 0) { ep[i] = idx; eo[i] = 0; }
    else {
      idx = EC.indexOf(b + a);
      if (idx < 0) return null;
      ep[i] = idx; eo[i] = 1;
    }
  }
  return [cp, co, ep, eo];
}
function unparse(cp: number[], co: number[], ep: number[], eo: number[]): string {
  const a = new Array(54);
  const FL = "URFDLB";
  for (let f = 0; f < 6; f++) a[f * 9 + 4] = FL[f];
  for (let i = 0; i < 8; i++) {
    const cols = CC[cp[i]];
    for (let j = 0; j < 3; j++) a[CT[i][(co[i] + j) % 3]] = cols[j];
  }
  for (let i = 0; i < 12; i++) {
    const cols = EC[ep[i]];
    if (eo[i] === 0) { a[ET[i][0]] = cols[0]; a[ET[i][1]] = cols[1]; }
    else { a[ET[i][0]] = cols[1]; a[ET[i][1]] = cols[0]; }
  }
  return a.join("");
}

// ---- coordinates ----
function binom(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k === 0 || k === n) return 1;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}
function twistOf(co: number[]): number {
  let v = 0; for (let i = 6; i >= 0; i--) v = v * 3 + co[i];
  return v;
}
function flipOf(eo: number[]): number {
  let v = 0; for (let i = 10; i >= 0; i--) v = v * 2 + eo[i];
  return v;
}
function sliceOf(ep: number[]): number {
  let rank = 0, k = 0;
  for (let s = 0; s < 12; s++) if (ep[s] >= 8) { k++; rank += binom(s, k); }
  return rank;
}
function lehmer(perm: number[]): number {
  const n = perm.length; let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0; for (let j = i + 1; j < n; j++) if (perm[j] < perm[i]) c++;
    idx = idx * (n - i) + c;
  }
  return idx;
}
function unrankPerm(n: number, idx: number): number[] {
  const avail: number[] = []; for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n); let rem = idx;
  for (let i = 0; i < n; i++) {
    let f = 1; for (let j = 1; j <= n - 1 - i; j++) f *= j;
    const d = Math.floor(rem / f); rem = rem % f;
    out[i] = avail.splice(d, 1)[0];
  }
  return out;
}
function sliceUnrank(r: number): number[] {
  const slots: number[] = []; let rem = r; let hi = 12;
  for (let k = 4; k >= 1; k--) {
    let chosen = -1;
    for (let s = hi - 1; s >= 0; s--) {
      if (binom(s, k) <= rem) { chosen = s; break; }
    }
    slots.push(chosen); rem -= binom(chosen, k); hi = chosen;
  }
  slots.sort((a, b) => a - b);
  return slots;
}

// ---- coordinate move tables ----
const twMove = new Uint16Array(2187 * 18);
const flMove = new Uint16Array(2048 * 18);
const slMove = new Uint16Array(495 * 18);
{
  // twist
  for (let v = 0; v < 2187; v++) {
    const co = new Array(8); let tmp = v, sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = tmp % 3; sum += co[i]; tmp = Math.floor(tmp / 3); }
    co[7] = (3 - (sum % 3)) % 3;
    const cp = [0,1,2,3,4,5,6,7], ep = [0,1,2,3,4,5,6,7,8,9,10,11], eo = new Array(12).fill(0);
    for (let m = 0; m < 18; m++) {
      const s = applyMoveNew(cp, co, ep, eo, m);
      twMove[v * 18 + m] = twistOf(s[1]);
    }
  }
  // flip
  for (let v = 0; v < 2048; v++) {
    const eo = new Array(12); let tmp = v, sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = tmp % 2; sum += eo[i]; tmp = Math.floor(tmp / 2); }
    eo[11] = sum % 2;
    const cp = [0,1,2,3,4,5,6,7], co = new Array(8).fill(0), ep = [0,1,2,3,4,5,6,7,8,9,10,11];
    for (let m = 0; m < 18; m++) {
      const s = applyMoveNew(cp, co, ep, eo, m);
      flMove[v * 18 + m] = flipOf(s[3]);
    }
  }
  // slice
  for (let v = 0; v < 495; v++) {
    const slots = sliceUnrank(v);
    const ep = new Array(12); let si = 0, ui = 0;
    for (let s = 0; s < 12; s++) {
      if (si < 4 && slots[si] === s) { ep[s] = 8 + si; si++; }
      else { ep[s] = ui; ui++; }
    }
    const cp = [0,1,2,3,4,5,6,7], co = new Array(8).fill(0), eo = new Array(12).fill(0);
    for (let m = 0; m < 18; m++) {
      const s = applyMoveNew(cp, co, ep, eo, m);
      slMove[v * 18 + m] = sliceOf(s[2]);
    }
  }
}
// ---- phase-2 move tables ----
const G1MOVES = [0,1,2,9,10,11,4,13,7,16];
const G1FACE = G1MOVES.map((m) => FACE_OF[m]);
const cpMove = new Uint16Array(40320 * 10);
const epMove = new Uint16Array(40320 * 10);
const slpMove = new Uint8Array(24 * 10);
{
  for (let v = 0; v < 40320; v++) {
    const cp = unrankPerm(8, v);
    const co = new Array(8).fill(0), eo = new Array(12).fill(0);
    const ep = new Array(12);
    // UD perm table uses ep slots 0..7 = this perm, slice slots identity 8..11
    for (let i = 0; i < 8; i++) ep[i] = cp[i]; // placeholder replaced below per table
    // corner-perm table: ep identity
    const epId = [0,1,2,3,4,5,6,7,8,9,10,11];
    for (let gi = 0; gi < 10; gi++) {
      const s = applyMoveNew(cp, co, epId, eo, G1MOVES[gi]);
      cpMove[v * 10 + gi] = lehmer(s[0]);
    }
    // UD-edge-perm table: cp identity, ep slots 0..7 = perm v, slice identity
    const cpId = [0,1,2,3,4,5,6,7];
    const ep2 = new Array(12);
    const perm8 = unrankPerm(8, v);
    for (let i = 0; i < 8; i++) ep2[i] = perm8[i];
    for (let i = 0; i < 4; i++) ep2[8 + i] = 8 + i;
    for (let gi = 0; gi < 10; gi++) {
      const s = applyMoveNew(cpId, co, ep2, eo, G1MOVES[gi]);
      epMove[v * 10 + gi] = lehmer(s[2].slice(0, 8));
    }
  }
  for (let v = 0; v < 24; v++) {
    const cpId = [0,1,2,3,4,5,6,7], co = new Array(8).fill(0), eo = new Array(12).fill(0);
    const ep = [0,1,2,3,4,5,6,7,8,9,10,11];
    const perm4 = unrankPerm(4, v);
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + perm4[i];
    for (let gi = 0; gi < 10; gi++) {
      const s = applyMoveNew(cpId, co, ep, eo, G1MOVES[gi]);
      slpMove[v * 10 + gi] = lehmer([s[2][8] - 8, s[2][9] - 8, s[2][10] - 8, s[2][11] - 8]);
    }
  }
}

// ---- pair tables (exact BFS) ----
function buildPair(nA: number, nB: number, moveA: Uint16Array | Uint8Array, moveB: Uint16Array | Uint8Array, nMoves: number, sA: number, sB: number): Uint8Array {
  const N = nA * nB;
  const dist = new Uint8Array(N).fill(255);
  const q = new Int32Array(N);
  const sIdx = sA * nB + sB;
  dist[sIdx] = 0; q[0] = sIdx;
  let head = 0, tail = 1, mx = 0;
  while (head < tail) {
    const idx = q[head++];
    const d = dist[idx];
    const a = Math.floor(idx / nB), b = idx - a * nB;
    const aBase = a * nMoves, bBase = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const na = moveA[aBase + m], nb = moveB[bBase + m];
      const ni = na * nB + nb;
      if (dist[ni] === 255) {
        dist[ni] = d + 1; if (d + 1 > mx) mx = d + 1;
        q[tail++] = ni;
      }
    }
  }
  (buildPair as any)._max = mx;
  return dist;
}
const hTF = buildPair(2187, 2048, twMove, flMove, 18, 0, 0); const maxTF = (buildPair as any)._max;
const hTS = buildPair(2187, 495, twMove, slMove, 18, 0, 494); const maxTS = (buildPair as any)._max;
const hFS = buildPair(2048, 495, flMove, slMove, 18, 0, 494); const maxFS = (buildPair as any)._max;
const hCPSL = buildPair(40320, 24, cpMove, slpMove, 10, 0, 0); const maxCPSL = (buildPair as any)._max;
const hEPSL = buildPair(40320, 24, epMove, slpMove, 10, 0, 0); const maxEPSL = (buildPair as any)._max;
console.error(`tables max hTF=${maxTF} hTS=${maxTS} hFS=${maxFS} hCPSL=${maxCPSL} hEPSL=${maxEPSL}`);
function h1of(tw: number, fl: number, sl: number): number {
  const a = hTF[tw * 2048 + fl], b = hTS[tw * 495 + sl], c = hFS[fl * 495 + sl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function h2of(cp: number, ep: number, sl: number): number {
  const a = hCPSL[cp * 24 + sl], b = hEPSL[ep * 24 + sl];
  return a > b ? a : b;
}

// ---- phase-2 IDA* ----
const p2Path = new Uint8Array(20);
let p2Len = 0;
function dfs2(d: number, cp: number, ep: number, sl: number, h: number, prevF: number, bound: number): boolean {
  if (h === 0) { p2Len = d; return true; }
  if (d + h > bound) return false;
  if (d === bound) return false;
  const cpBase = cp * 10, epBase = ep * 10, slBase = sl * 10;
  for (let gi = 0; gi < 10; gi++) {
    const f = G1FACE[gi];
    if (f === prevF) continue;
    const cp2 = cpMove[cpBase + gi], ep2 = epMove[epBase + gi], sl2 = slpMove[slBase + gi];
    let ha = hCPSL[cp2 * 24 + sl2]; const hb = hEPSL[ep2 * 24 + sl2]; if (hb > ha) ha = hb;
    if (d + 1 + ha > bound) continue;
    if (dfs2(d + 1, cp2, ep2, sl2, ha, f, bound)) {
      p2Path[d] = G1MOVES[gi];
      return true;
    }
  }
  return false;
}
function phase2(cp: number, ep: number, sl: number, maxD: number): number[] | null {
  if (maxD < 0) return null;
  const h0 = h2of(cp, ep, sl);
  for (let b = 0; b <= maxD; b++) {
    if (h0 > b) continue;
    if (dfs2(0, cp, ep, sl, h0, -1, b)) {
      const out: number[] = [];
      for (let i = 0; i < p2Len; i++) out.push(p2Path[i]);
      return out;
    }
  }
  return null;
}

// ---- phase-1 DFS ----
let guardRejects = 0;
let parityRejects = 0;
let invVerifyFail = 0;
let deepUsed = 0;
const DEEP_LIMIT = 75000000;

interface Holder { best: number; sol: number[] | null; }
interface Shared { used: number; limit: number; }

// Run state in module globals (hot path: avoids per-node object access).
let G_root: number[][];
let G_bound: number; let G_mode: number; let G_core: boolean; let G_nodeCap: number;
let G_stop: number; let G_shared: Shared | null; let G_countDeep: boolean;
let G_holder: Holder; let G_sink: ((cand: number[]) => boolean) | null;
let G_nodes: number; let G_abort: boolean;
let G_entries: { depth: number; path: number[]; cp: number; ep: number; sl: number }[] | null;
let G_seen: Map<number, number> | null;
const R_path = new Uint8Array(20);
// mode-2 scratch per depth: child data
const S_m = new Int32Array(20 * 18);
const S_tw = new Int32Array(20 * 18);
const S_fl = new Int32Array(20 * 18);
const S_sl = new Int32Array(20 * 18);
const S_h = new Int32Array(20 * 18);
const OPP = [3, 4, 5, 0, 1, 2];

function replayTriple(depth: number): { cp: number; ep: number; sl: number } | null {
  const moves: number[] = [];
  for (let i = 0; i < depth; i++) moves.push(R_path[i]);
  const st = applySeq(G_root[0], G_root[1], G_root[2], G_root[3], moves);
  const tw = twistOf(st[1]), fl = flipOf(st[3]), sl = sliceOf(st[2]);
  if (tw !== 0 || fl !== 0 || sl !== 494) { guardRejects++; return null; }
  // Parity guard: a real G1 state has even total permutation parity.
  // An odd-parity triple is unreachable in phase 2 and would hang IDA*;
  // reject it here instead of ever handing it to phase2.
  let inv = 0;
  const cpA = st[0], epA = st[2];
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cpA[j] < cpA[i]) inv++;
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) if (epA[j] < epA[i]) inv++;
  if (inv % 2 !== 0) { parityRejects++; return null; }
  return { cp: lehmer(st[0]), ep: lehmer(st[2].slice(0, 8)), sl: lehmer([st[2][8] - 8, st[2][9] - 8, st[2][10] - 8, st[2][11] - 8]) };
}

function handleEntry(depth: number): void {
  if (G_core) {
    const t = replayTriple(depth);
    if (!t) return;
    const key = (t.cp * 40320 + t.ep) * 24 + t.sl;
    const prev = G_seen!.get(key);
    if (prev !== undefined && prev <= depth) return;
    G_seen!.set(key, depth);
    const pp: number[] = [];
    for (let i = 0; i < depth; i++) pp.push(R_path[i]);
    G_entries!.push({ depth, path: pp, cp: t.cp, ep: t.ep, sl: t.sl });
    return;
  }
  // inline
  if (depth >= G_holder.best) return;
  const t = replayTriple(depth);
  if (!t) return;
  const h2 = h2of(t.cp, t.ep, t.sl);
  if (depth + h2 >= G_holder.best) return;
  const p2 = phase2(t.cp, t.ep, t.sl, G_holder.best - depth - 1);
  if (!p2) return;
  const cand: number[] = [];
  for (let i = 0; i < depth; i++) cand.push(R_path[i]);
  for (const m of p2) cand.push(m);
  if (cand.length >= G_holder.best) return;
  if (G_sink) {
    const ok = G_sink(cand);
    if (ok && G_holder.best <= G_stop) G_abort = true;
  } else {
    G_holder.best = cand.length;
    G_holder.sol = cand.slice();
    if (G_holder.best <= G_stop) G_abort = true;
  }
}

function dfs1(d: number, tw: number, fl: number, sl: number, h: number, prevF: number, prevPrevF: number): void {
  G_nodes++;
  if (G_shared) {
    G_shared.used++;
    if (G_shared.used > G_shared.limit) { G_abort = true; return; }
  }
  if (G_countDeep) {
    deepUsed++;
    if (deepUsed > DEEP_LIMIT) { G_abort = true; return; }
  }
  if (G_nodes > G_nodeCap) { G_abort = true; return; }
  if (d + h > G_bound) return;
  // Deferred abort: handle a G1 entry BEFORE checking the abort flag, and
  // do not check abort in the expansion loop below. The abort flag is set
  // by handleEntry when best reaches the stop threshold; the entry that
  // sets it is a sibling away from a shorter solution (the redundant-join
  // version is visited one node before the shorter version), so the
  // shorter version must still be visited. The unwind after the flag is
  // set enters only pending sibling roots (bounded, ~hundreds of nodes).
  if (tw === 0 && fl === 0 && sl === 494) { handleEntry(d); return; }
  if (G_abort) return;
  if (d === G_bound) return;
  const twBase = tw * 18, flBase = fl * 18, slBase = sl * 18;
  if (G_mode === 2) {
    const base = d * 18;
    let n = 0;
    for (let m = 0; m < 18; m++) {
      const f = FACE_OF[m];
      if (f === prevF) continue;
      if (prevPrevF >= 0 && f === prevPrevF && OPP[prevF] === f) continue;
      if (prevF >= 0 && OPP[prevF] === f && f < prevF) continue;
      const tw2 = twMove[twBase + m], fl2 = flMove[flBase + m], sl2 = slMove[slBase + m];
      let ha = hTF[tw2 * 2048 + fl2]; const hb = hTS[tw2 * 495 + sl2]; if (hb > ha) ha = hb;
      const hc = hFS[fl2 * 495 + sl2]; if (hc > ha) ha = hc;
      if (d + 1 + ha > G_bound) continue;
      S_m[base + n] = m; S_tw[base + n] = tw2; S_fl[base + n] = fl2; S_sl[base + n] = sl2; S_h[base + n] = ha;
      n++;
    }
    for (let i = 1; i < n; i++) {
      const km = S_m[base + i], ktw = S_tw[base + i], kfl = S_fl[base + i], ksl = S_sl[base + i], kh = S_h[base + i];
      let j = i - 1;
      while (j >= 0 && (S_h[base + j] > kh || (S_h[base + j] === kh && S_m[base + j] > km))) {
        S_m[base + j + 1] = S_m[base + j]; S_tw[base + j + 1] = S_tw[base + j];
        S_fl[base + j + 1] = S_fl[base + j]; S_sl[base + j + 1] = S_sl[base + j]; S_h[base + j + 1] = S_h[base + j];
        j--;
      }
      S_m[base + j + 1] = km; S_tw[base + j + 1] = ktw; S_fl[base + j + 1] = kfl; S_sl[base + j + 1] = ksl; S_h[base + j + 1] = kh;
    }
    for (let i = 0; i < n; i++) {
      const m = S_m[base + i];
      R_path[d] = m;
      dfs1(d + 1, S_tw[base + i], S_fl[base + i], S_sl[base + i], S_h[base + i], FACE_OF[m], prevF);
    }
    return;
  }
  const lo = G_mode === 1 ? 17 : 0, hi = G_mode === 1 ? -1 : 18, step = G_mode === 1 ? -1 : 1;
  for (let m = lo; m !== hi; m += step) {
    const f = FACE_OF[m];
    if (f === prevF) continue;
    if (prevPrevF >= 0 && f === prevPrevF && OPP[prevF] === f) continue;
    if (prevF >= 0 && OPP[prevF] === f && f < prevF) continue;
    const tw2 = twMove[twBase + m], fl2 = flMove[flBase + m], sl2 = slMove[slBase + m];
    let ha = hTF[tw2 * 2048 + fl2]; const hb = hTS[tw2 * 495 + sl2]; if (hb > ha) ha = hb;
    const hc = hFS[fl2 * 495 + sl2]; if (hc > ha) ha = hc;
    if (d + 1 + ha > G_bound) continue;
    R_path[d] = m;
    dfs1(d + 1, tw2, fl2, sl2, ha, f, prevF);
  }
}

function runPhase1(root: number[][], bound: number, mode: number, variant: string, nodeCap: number, stopThreshold: number, shared: Shared | null, countDeep: boolean, holder: Holder, sink: ((cand: number[]) => boolean) | null): number {
  G_root = root; G_bound = bound; G_mode = mode; G_core = variant === "core";
  G_nodeCap = nodeCap; G_stop = stopThreshold; G_shared = shared; G_countDeep = countDeep;
  G_holder = holder; G_sink = sink; G_nodes = 0; G_abort = false;
  G_entries = G_core ? [] : null;
  G_seen = G_core ? new Map() : null;
  const tw = twistOf(root[1]), fl = flipOf(root[3]), sl = sliceOf(root[2]);
  dfs1(0, tw, fl, sl, h1of(tw, fl, sl), -1, -1);
  if (G_core && G_entries) {
    const ents = G_entries.map((e) => ({ ...e, key: e.depth + h2of(e.cp, e.ep, e.sl) }));
    ents.sort((a, b) => a.key - b.key);
    for (const e of ents) {
      if (G_abort) break;
      if (e.key >= holder.best) break;
      const p2 = phase2(e.cp, e.ep, e.sl, holder.best - e.depth - 1);
      if (!p2) continue;
      const total = e.depth + p2.length;
      if (total < holder.best) {
        holder.best = total;
        holder.sol = e.path.concat(p2);
      }
    }
  }
  return G_nodes;
}

// ---- frames ----
const ROTX = [18,19,20,21,22,23,24,25,26,15,12,9,16,13,10,17,14,11,27,28,29,30,31,32,33,34,35,53,52,51,50,49,48,47,46,45,38,41,44,37,40,43,36,39,42,8,7,6,5,4,3,2,1,0];
const ROTZ = [11,14,17,10,13,16,9,12,15,29,32,35,28,31,34,27,30,33,20,23,26,19,22,25,18,21,24,38,41,44,37,40,43,36,39,42,2,5,8,1,4,7,0,3,6,51,48,45,52,49,46,53,50,47];
const MAPX = [5,1,0,2,4,3];
const MAPZ = [4,0,2,1,3,5];
const RELABEL_X = [2, 1, 3, 5, 4, 0];
const RELABEL_Z = [1, 3, 2, 4, 0, 5];
function rotateStr(s: string, rot: number[], faceMap: number[]): string {
  // Whole-cube rotation = move stickers to new positions AND relabel colours
  // by the face permutation (conjugation: changes the UD axis while keeping
  // the cube solvable to identity in the new frame). faceMap[oldFace] = newFace.
  const FL = "URFDLB";
  const a = new Array(54);
  for (let i = 0; i < 54; i++) a[rot[i]] = FL[faceMap[FL.indexOf(s[i])]];
  return a.join("");
}
function mapMoves(moves: number[], map: number[]): number[] {
  return moves.map((m) => map[FACE_OF[m]] * 3 + (m % 3));
}

// ---- inverse ----
function invertState(st: number[][]): number[][] {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[st[0][i]] = i; co[st[0][i]] = (3 - st[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[st[2][i]] = i; eo[st[2][i]] = st[3][i]; }
  return [cp, co, ep, eo];
}
function invertMove(m: number): number {
  const f = FACE_OF[m], p = m % 3;
  return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
}
function invertSeq(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = moves.length - 1; i >= 0; i--) out.push(invertMove(moves[i]));
  return out;
}

// ---- main schedule ----
const PARS: Record<string, number> = { i001: 14, i002: 15, i003: 14, i004: 14, i005: 16, i006: 14, i007: 14, i008: 15, i009: 16, i010: 15 };
const inDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const ids = fs.readdirSync(inDir).filter((d) => {
  try { return fs.statSync(path.join(inDir, d)).isDirectory() && fs.existsSync(path.join(inDir, d, "cube.txt")); } catch { return false; }
}).sort();
interface CubeRec { id: string; str: string; st: number[][]; rootH1: number; best: number; sol: number[] | null; }
const cubes: CubeRec[] = [];
for (const id of ids) {
  const str = fs.readFileSync(path.join(inDir, id, "cube.txt"), "utf8").trim();
  const st = parseCube(str);
  if (!st) { console.error(`parse fail ${id}`); continue; }
  const rt = unparse(st[0], st[1], st[2], st[3]);
  if (rt !== str) console.error(`roundtrip FAIL ${id}`);
  cubes.push({ id, str, st, rootH1: h1of(twistOf(st[1]), flipOf(st[3]), sliceOf(st[2])), best: 99, sol: null });
}
let coreNodes = 0, stageCNodes = 0, stageENodes = 0, stageFNodes = 0;

// Stage A
for (const c of cubes) {
  const frames: { frame: number; str: string; h1: number }[] = [];
  frames.push({ frame: 0, str: c.str, h1: c.rootH1 });
  const s1 = rotateStr(c.str, ROTX, RELABEL_X);
  const st1 = parseCube(s1)!;
  frames.push({ frame: 1, str: s1, h1: h1of(twistOf(st1[1]), flipOf(st1[3]), sliceOf(st1[2])) });
  const s2 = rotateStr(c.str, ROTZ, RELABEL_Z);
  const st2 = parseCube(s2)!;
  frames.push({ frame: 2, str: s2, h1: h1of(twistOf(st2[1]), flipOf(st2[3]), sliceOf(st2[2])) });
  frames.sort((a, b) => a.h1 - b.h1 || a.frame - b.frame);
  for (const fr of frames) {
    if (c.best <= 18) break;
    const fst = parseCube(fr.str)!;
    const holder: Holder = { best: c.best, sol: null };
    const n = runPhase1(fst, 12, 0, "core", 5000000, 99, null, false, holder, null);
    coreNodes += n;
    if (holder.sol && holder.best < c.best) {
      let sol = holder.sol;
      if (fr.frame === 1) sol = mapMoves(sol, MAPX);
      else if (fr.frame === 2) sol = mapMoves(sol, MAPZ);
      const chk = applySeq(c.st[0], c.st[1], c.st[2], c.st[3], sol);
      if (!isSolved(chk[0], chk[1], chk[2], chk[3])) { console.error(`FRAME VERIFY FAIL ${c.id} frame${fr.frame}`); continue; }
      c.best = holder.best; c.sol = sol;
    }
    console.error(`A ${c.id} frame${fr.frame} h1=${fr.h1} nodes=${n} best=${c.best}`);
  }
}
console.error(`stageA moves=${cubes.map((c) => c.best).join(",")} coreNodes=${coreNodes}`);

// Stage C — shared 48M, root-h1 asc, bound 14 inline reverse, stop <=18
{
  const shared: Shared = { used: 0, limit: 48000000 };
  const queue = cubes.filter((c) => c.best >= 20).sort((a, b) => a.rootH1 - b.rootH1 || (a.id < b.id ? -1 : 1));
  for (const c of queue) {
    if (shared.used >= shared.limit) break;
    if (deepUsed >= DEEP_LIMIT) break;
    const holder: Holder = { best: c.best, sol: c.sol };
    const n = runPhase1(c.st, 14, 1, "inline", 40000000, 18, shared, true, holder, null);
    stageCNodes += n;
    c.best = holder.best; c.sol = holder.sol;
    console.error(`C ${c.id} rootH1=${c.rootH1} nodes=${n} shared=${shared.used} best=${c.best}`);
  }
  console.error(`stageC total=${stageCNodes} shared=${shared.used}`);
}
// Stage D dropped.
// Stage E — global 5M, root-h1 asc, bound 14 inline best-first, stop <=18
{
  const shared: Shared = { used: 0, limit: 5000000 };
  const queue = cubes.filter((c) => c.best >= 19).sort((a, b) => a.rootH1 - b.rootH1 || (a.id < b.id ? -1 : 1));
  for (const c of queue) {
    if (shared.used >= shared.limit) break;
    if (deepUsed >= DEEP_LIMIT) break;
    const holder: Holder = { best: c.best, sol: c.sol };
    const n = runPhase1(c.st, 14, 2, "inline", 2500000, 18, shared, true, holder, null);
    stageENodes += n;
    c.best = holder.best; c.sol = holder.sol;
    console.error(`E ${c.id} rootH1=${c.rootH1} nodes=${n} shared=${shared.used} best=${c.best}`);
  }
  console.error(`stageE total=${stageENodes} shared=${shared.used}`);
}
// Stage F — global 21M, root-h1 DESC, inverse search
{
  const shared: Shared = { used: 0, limit: 21000000 };
  const queue = cubes.filter((c) => c.best >= 19).sort((a, b) => b.rootH1 - a.rootH1 || (a.id < b.id ? -1 : 1));
  for (const c of queue) {
    if (shared.used >= shared.limit) break;
    if (deepUsed >= DEEP_LIMIT) break;
    const inv = invertState(c.st);
    const tw = twistOf(inv[1]), fl = flipOf(inv[3]), sl = sliceOf(inv[2]);
    const TF = hTF[tw * 2048 + fl], TS = hTS[tw * 495 + sl];
    const holder: Holder = { best: c.best, sol: c.sol };
    const sink = (candInv: number[]): boolean => {
      const mapped = invertSeq(candInv);
      const s = applySeq(c.st[0], c.st[1], c.st[2], c.st[3], mapped);
      if (!isSolved(s[0], s[1], s[2], s[3])) { invVerifyFail++; return false; }
      if (mapped.length < holder.best) { holder.best = mapped.length; holder.sol = mapped; return true; }
      return false;
    };
    const runInv = (bound: number, mode: number, cap: number, stop: number): number => {
      if (shared.used >= shared.limit || deepUsed >= DEEP_LIMIT) return 0;
      return runPhase1(inv, bound, mode, "inline", cap, stop, shared, true, holder, sink);
    };
    let nTot = 0;
    if (TS <= 5) {
      nTot += runInv(13, 2, 4000000, 17);
      if (holder.best >= 19) nTot += runInv(13, 0, 8000000, 17);
      if (holder.best >= 19) nTot += runInv(14, 0, 4000000, 18);
    } else if (TF <= 7) {
      nTot += runInv(14, 0, 8000000, 18);
    } else {
      nTot += runInv(13, 0, 8000000, 17);
      if (holder.best >= 19) nTot += runInv(14, 0, 4000000, 18);
    }
    stageFNodes += nTot;
    c.best = holder.best; c.sol = holder.sol;
    console.error(`F ${c.id} rootH1=${c.rootH1} invTF=${TF} invTS=${TS} nodes=${nTot} shared=${shared.used} best=${c.best}`);
  }
  console.error(`stageF total=${stageFNodes} shared=${shared.used}`);
}
// Fallback
for (const c of cubes) {
  if (!c.sol) {
    const holder: Holder = { best: 99, sol: null };
    runPhase1(c.st, 12, 0, "core", 1000000000, 99, null, false, holder, null);
    c.best = holder.best; c.sol = holder.sol;
    console.error(`fallback ${c.id} best=${c.best}`);
  }
}
// Output
let score = 0, scored = 0;
for (const c of cubes) {
  const dir = path.join(outDir, c.id);
  fs.mkdirSync(dir, { recursive: true });
  const txt = c.sol ? c.sol.map((m) => MOVE_NAMES[m]).join(" ") + "\n" : "\n";
  fs.writeFileSync(path.join(dir, "solution.txt"), txt);
  if (PARS[c.id] !== undefined && c.sol) {
    const par = PARS[c.id], mv = c.sol.length;
    score += 200 + 800 * Math.min(1, par / mv) * Math.min(1, par / mv);
    scored++;
  }
  console.error(`OUT ${c.id} moves=${c.sol ? c.sol.length : 0} sol=${c.sol ? c.sol.map((m) => MOVE_NAMES[m]).join(" ") : ""}`);
}
if (scored === 10) console.error(`SCORE=${Math.round(score / 10 * 1000)}`);
console.error(`nodes core=${coreNodes} C=${stageCNodes} E=${stageENodes} F=${stageFNodes} deep=${deepUsed} guardRejects=${guardRejects} parityRejects=${parityRejects} invVerifyFail=${invVerifyFail}`);
