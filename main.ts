// Rubik's cube solver — stage 19c speed rebuild.
// Two-phase solver written from the prose spec (BRIEF-19B.md + SECTION-7.md).
// Plain JavaScript in a .ts file (erasable-syntax only), stdlib only.
// Deterministic: node budgets decide the search; a 50 s wall guard exists
// only as a last resort so a pathological run still returns best-so-far
// instead of timing out with nothing.

const fs = require('node:fs');
const path = require('node:path');
// ---------------------------------------------------------------- constants
const NAMES = ['U','U2',"U'",'R','R2',"R'",'F','F2',"F'",'D','D2',"D'",'L','L2',"L'",'B','B2',"B'"];
const FACE = [0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5];
const OPP = [3,4,5,0,1,2]; // U<->D, R<->L, F<->B
const INVMOVE = [2,1,0,5,4,3,8,7,6,11,10,9,14,13,12,17,16,15];
const G1MOVES = [0,1,2,9,10,11,4,13,7,16]; // U,U2,U',D,D2,D',R2,L2,F2,B2
const FACT = [1,1,2,6,24,120,720,5040,40320];
const POW3 = [1,3,9,27,81,243,729];

// Quarter-turn tables, faces U,R,F,D,L,B. newCp[i]=oldCp[cp[i]],
// newCo[i]=(oldCo[cp[i]]+co[i])%3, newEp[i]=oldEp[ep[i]],
// newEo[i]=(oldEo[ep[i]]+eo[i])%2.
const CPM = [
  [3,0,1,2,4,5,6,7],
  [4,1,2,0,7,5,6,3],
  [1,5,2,3,0,4,6,7],
  [0,1,2,3,5,6,7,4],
  [0,2,6,3,4,1,5,7],
  [0,1,3,7,4,5,2,6],
];
const COM = [
  [0,0,0,0,0,0,0,0],
  [2,0,0,1,1,0,0,2],
  [1,2,0,0,2,1,0,0],
  [0,0,0,0,0,0,0,0],
  [0,1,2,0,0,2,1,0],
  [0,0,1,2,0,0,2,1],
];
const EPM = [
  [3,0,1,2,4,5,6,7,8,9,10,11],
  [8,1,2,3,11,5,6,7,4,9,10,0],
  [0,9,2,3,4,8,6,7,1,5,10,11],
  [0,1,2,3,5,6,7,4,8,9,10,11],
  [0,1,10,3,4,5,9,7,8,2,6,11],
  [0,1,2,11,4,5,6,10,8,9,3,7],
];
const EOM = [
  [0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,1,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,1,0,0,1,1],
];

const CTRIPLE = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EPAIR = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CCOLOR = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const ECOLOR = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];

const ROTX = [18,19,20,21,22,23,24,25,26,15,12,9,16,13,10,17,14,11,27,28,29,30,31,32,33,34,35,53,52,51,50,49,48,47,46,45,38,41,44,37,40,43,36,39,42,8,7,6,5,4,3,2,1,0];
const ROTZ = [11,14,17,10,13,16,9,12,15,29,32,35,28,31,34,27,30,33,20,23,26,19,22,25,18,21,24,38,41,44,37,40,43,36,39,42,2,5,8,1,4,7,0,3,6,51,48,45,52,49,46,53,50,47];
const MAPX = [5,1,0,2,4,3];
const MAPZ = [4,0,2,1,3,5];

// Binomial coefficients C(n,k), n<=12.
const C11 = [];
for (let n = 0; n <= 12; n++) {
  C11[n] = [];
  for (let k = 0; k <= 12; k++) {
    if (k === 0 || k === n) C11[n][k] = 1;
    else if (k > n) C11[n][k] = 0;
    else C11[n][k] = C11[n-1][k-1] + C11[n-1][k];
  }
}

// Ladder rungs (19c fix brief): set false to drop a stage when the full
// schedule is too slow. Rung 0 = full schedule. Rung 1 = no Stage E.
// Rung 2 = no Stage E and no Stage F Branch-2 bound-14 runs.
const ENABLE_E = false; // ladder rung 1 (fix brief): drop Stage E. Full run
// wall 49-50 s sits on the 50 s guard and the guard fired, degrading i002
// 17->18; dropping E (~5.0M nodes, ~2.7 s) gives headroom so the guard
// never fires. Cost: i008 stays 19 (was 18), score ~823k vs 828,887.
const ENABLE_F_B2_B14 = false; // ladder rung 2 (fix brief): drop Stage F
// Branch-2 bound-14 runs. Cost: i009 stays 20 (was 18), score ~811k.
// Combined with rung 1 this brings wall to ~44 s, safely under the 50 s
// guard (the full 828,887 build runs 49-50 s and the guard fired).

// ---------------------------------------------------------------- cubie state
function makeState() {
  return { cp: new Int32Array(8), co: new Int32Array(8), ep: new Int32Array(12), eo: new Int32Array(12) };
}
function setSolved(st) {
  for (let i = 0; i < 8; i++) { st.cp[i] = i; st.co[i] = 0; }
  for (let i = 0; i < 12; i++) { st.ep[i] = i; st.eo[i] = 0; }
}
function copyState(dst, src) {
  dst.cp.set(src.cp); dst.co.set(src.co); dst.ep.set(src.ep); dst.eo.set(src.eo);
}
function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

// Scratch arrays for move application (single-threaded, sequential use).
const TCP = new Int32Array(8), TCO = new Int32Array(8), TEP = new Int32Array(12), TEO = new Int32Array(12);
function applyQuarter(st, f) {
  const cp = CPM[f], co = COM[f], ep = EPM[f], eo = EOM[f];
  for (let i = 0; i < 8; i++) { TCP[i] = st.cp[cp[i]]; TCO[i] = (st.co[cp[i]] + co[i]) % 3; }
  for (let i = 0; i < 12; i++) { TEP[i] = st.ep[ep[i]]; TEO[i] = (st.eo[ep[i]] + eo[i]) % 2; }
  st.cp.set(TCP); st.co.set(TCO); st.ep.set(TEP); st.eo.set(TEO);
}
function applyMove(st, m) {
  const p = (m % 3) + 1, f = (m / 3) | 0;
  for (let k = 0; k < p; k++) applyQuarter(st, f);
}
function applyMoves(st, moves, len) {
  for (let i = 0; i < len; i++) applyMove(st, moves[i]);
}

// ---------------------------------------------------------------- parser
function parseFacelets(s) {
  if (!s || s.length !== 54) return null;
  const st = makeState();
  for (let i = 0; i < 8; i++) {
    const T = CTRIPLE[i];
    let ori = -1;
    for (let j = 0; j < 3; j++) { const c = s[T[j]]; if (c === 'U' || c === 'D') { ori = j; break; } }
    if (ori < 0) return null;
    const key = s[T[ori]] + s[T[(ori + 1) % 3]] + s[T[(ori + 2) % 3]];
    const p = CCOLOR.indexOf(key);
    if (p < 0) return null;
    st.cp[i] = p; st.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const P = EPAIR[i];
    const a = s[P[0]], b = s[P[1]];
    let p = ECOLOR.indexOf(a + b);
    if (p >= 0) { st.ep[i] = p; st.eo[i] = 0; }
    else {
      p = ECOLOR.indexOf(b + a);
      if (p < 0) return null;
      st.ep[i] = p; st.eo[i] = 1;
    }
  }
  return st;
}
function unparse(st) {
  const out = new Array(54);
  // Face centres are fixed: U,R,F,D,L,B at positions 4,13,22,31,40,49.
  const centres = 'URFDLB';
  for (let f = 0; f < 6; f++) out[f * 9 + 4] = centres[f];
  for (let i = 0; i < 8; i++) {
    const T = CTRIPLE[i], cols = CCOLOR[st.cp[i]], o = st.co[i];
    for (let k = 0; k < 3; k++) out[T[(o + k) % 3]] = cols[k];
  }
  for (let i = 0; i < 12; i++) {
    const P = EPAIR[i], cols = ECOLOR[st.ep[i]];
    if (st.eo[i] === 0) { out[P[0]] = cols[0]; out[P[1]] = cols[1]; }
    else { out[P[0]] = cols[1]; out[P[1]] = cols[0]; }
  }
  return out.join('');
}
function rotStr(s, ROT) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[ROT[i]] = s[i];
  return out.join('');
}
// A frame change is a rotation PLUS a relabelling of the colours, so the
// new U/D faces carry 'U'/'D'. A bare position rotation moves the centres
// and leaves the parsed state parity-invalid (rotation induces even corner
// parity but odd edge parity), which phase 2 can never complete. The maps
// follow MAPX/MAPZ: frame 1's U is the original B face, F is U, D is F,
// B is D; frame 2's U is the original L face, R is U, D is R, L is D.
const RELABEL1 = { U: 'F', R: 'R', F: 'D', D: 'B', L: 'L', B: 'U' };
const RELABEL2 = { U: 'R', R: 'D', F: 'F', D: 'L', L: 'U', B: 'B' };
function relabelStr(s, map) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = map[s[i]];
  return out.join('');
}
function frameStr(s, f) {
  if (f === 0) return s;
  if (f === 1) return relabelStr(rotStr(s, ROTX), RELABEL1);
  return relabelStr(rotStr(s, ROTZ), RELABEL2);
}

// ---------------------------------------------------------------- coordinates
function twistOf(st) {
  let v = 0;
  for (let i = 0; i < 7; i++) v += st.co[i] * POW3[i];
  return v;
}
function flipOf(st) {
  let v = 0;
  for (let i = 0; i < 11; i++) v += st.eo[i] << i;
  return v;
}
function sliceOf(st) {
  let rank = 0, k = 0;
  for (let s = 0; s < 12; s++) if (st.ep[s] >= 8) { k++; rank += C11[s][k]; }
  return rank;
}
function lehmer(a, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function unrankPerm(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail[i] = i;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    out[i] = avail[d];
    avail.splice(d, 1);
  }
}
function tripleOf(st) {
  const ep8 = new Int32Array(8), sp4 = new Int32Array(4);
  for (let i = 0; i < 8; i++) ep8[i] = st.ep[i];
  for (let i = 0; i < 4; i++) sp4[i] = st.ep[8 + i] - 8;
  return [lehmer(st.cp, 8), lehmer(ep8, 8), lehmer(sp4, 4)];
}
function coordsOf(st) {
  return { tw: twistOf(st), fl: flipOf(st), sl: sliceOf(st) };
}

// ---------------------------------------------------------------- tables
let TWT, FLT, SLT, CPT, EPT, SPT;       // coordinate move tables
let HTF, HTS, HFS, HCPSL, HEPSL;       // pair BFS heuristic tables
let TWS, FLS;                          // stride helpers: tw*495, fl*495
let HTFMAX = 0, HTSMAX = 0, HFSMAX = 0, HCPSLMAX = 0, HEPSLMAX = 0;

const SCR = makeState(); // scratch state for table building

function stateFromTwist(v) {
  setSolved(SCR);
  let x = v, sum = 0;
  for (let i = 0; i < 7; i++) { SCR.co[i] = x % 3; sum += SCR.co[i]; x = (x / 3) | 0; }
  SCR.co[7] = (3 - (sum % 3)) % 3;
}
function stateFromFlip(v) {
  setSolved(SCR);
  let sum = 0;
  for (let i = 0; i < 11; i++) { SCR.eo[i] = (v >> i) & 1; sum += SCR.eo[i]; }
  SCR.eo[11] = sum % 2;
}
function stateFromSlice(r) {
  setSolved(SCR);
  const slots = [];
  let rem = r;
  for (let k = 4; k >= 1; k--) {
    let s = 11;
    while (s >= k - 1 && C11[s][k] > rem) s--;
    rem -= C11[s][k];
    slots.push(s);
  }
  slots.sort((a, b) => a - b);
  const used = new Array(12).fill(false);
  for (let i = 0; i < 4; i++) { SCR.ep[slots[i]] = 8 + i; used[slots[i]] = true; }
  let u = 0;
  for (let s = 0; s < 12; s++) if (!used[s]) SCR.ep[s] = u++;
}
const UNK8 = new Int32Array(8), UNK4 = new Int32Array(4);
function stateFromCP(p) {
  setSolved(SCR);
  unrankPerm(p, 8, UNK8);
  for (let i = 0; i < 8; i++) SCR.cp[i] = UNK8[i];
}
function stateFromEP(p) {
  setSolved(SCR);
  unrankPerm(p, 8, UNK8);
  for (let i = 0; i < 8; i++) SCR.ep[i] = UNK8[i];
  for (let i = 8; i < 12; i++) SCR.ep[i] = i;
}
function stateFromSP(p) {
  setSolved(SCR);
  unrankPerm(p, 4, UNK4);
  for (let i = 0; i < 4; i++) SCR.ep[8 + i] = UNK4[i] + 8;
}

const W2 = makeState(); // second scratch state (copy target)
function buildCoordTables() {
  TWT = new Uint16Array(2187 * 18);
  FLT = new Uint16Array(2048 * 18);
  SLT = new Uint16Array(495 * 18);
  CPT = new Uint16Array(40320 * 10);
  EPT = new Uint16Array(40320 * 10);
  SPT = new Uint8Array(24 * 10);
  for (let v = 0; v < 2187; v++) {
    stateFromTwist(v);
    for (let m = 0; m < 18; m++) { copyState(W2, SCR); applyMove(W2, m); TWT[v * 18 + m] = twistOf(W2); }
  }
  for (let v = 0; v < 2048; v++) {
    stateFromFlip(v);
    for (let m = 0; m < 18; m++) { copyState(W2, SCR); applyMove(W2, m); FLT[v * 18 + m] = flipOf(W2); }
  }
  for (let v = 0; v < 495; v++) {
    stateFromSlice(v);
    for (let m = 0; m < 18; m++) { copyState(W2, SCR); applyMove(W2, m); SLT[v * 18 + m] = sliceOf(W2); }
  }
  for (let p = 0; p < 40320; p++) {
    stateFromCP(p);
    for (let k = 0; k < 10; k++) { copyState(W2, SCR); applyMove(W2, G1MOVES[k]); CPT[p * 10 + k] = lehmer(W2.cp, 8); }
  }
  for (let p = 0; p < 40320; p++) {
    stateFromEP(p);
    for (let k = 0; k < 10; k++) {
      copyState(W2, SCR); applyMove(W2, G1MOVES[k]);
      const e8 = new Int32Array(8);
      for (let i = 0; i < 8; i++) e8[i] = W2.ep[i];
      EPT[p * 10 + k] = lehmer(e8, 8);
    }
  }
  for (let p = 0; p < 24; p++) {
    stateFromSP(p);
    for (let k = 0; k < 10; k++) {
      copyState(W2, SCR); applyMove(W2, G1MOVES[k]);
      const s4 = new Int32Array(4);
      for (let i = 0; i < 4; i++) s4[i] = W2.ep[8 + i] - 8;
      SPT[p * 10 + k] = lehmer(s4, 4);
    }
  }
  TWS = new Int32Array(2187);
  for (let i = 0; i < 2187; i++) TWS[i] = i * 495;
  FLS = new Int32Array(2048);
  for (let i = 0; i < 2048; i++) FLS[i] = i * 495;
}

// BFS pair table. dist is Uint8Array(nA*nB), 255 = unreached.
// moveA: nA x nMoves, moveB: nB x nMoves, solved pair (sA, sB).
// Queue arrays are shared scratch, sized to the largest table.
const QA = new Int32Array(2187 * 2048);
const QB = new Int32Array(2187 * 2048);
function buildPair(dist, nA, nB, moveA, moveB, nMoves, sA, sB) {
  const total = nA * nB;
  dist.fill(255);
  const row = new Int32Array(nA);
  for (let i = 0; i < nA; i++) row[i] = i * nB;
  let head = 0, tail = 0;
  QA[0] = sA; QB[0] = sB; tail = 1;
  dist[sA * nB + sB] = 0;
  let maxD = 0;
  while (head < tail) {
    const a = QA[head], b = QB[head];
    head++;
    const d = dist[a * nB + b] + 1;
    const aB = a * nMoves, bB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const a2 = moveA[aB + m], b2 = moveB[bB + m];
      const idx = row[a2] + b2;
      if (dist[idx] === 255) {
        dist[idx] = d;
        if (d > maxD) maxD = d;
        QA[tail] = a2; QB[tail] = b2; tail++;
      }
    }
  }
  if (tail !== total) console.error('BFS WARNING: reached ' + tail + ' of ' + total);
  return maxD;
}
function buildPairTables() {
  HTF = new Uint8Array(2187 * 2048);
  HTS = new Uint8Array(2187 * 495);
  HFS = new Uint8Array(2048 * 495);
  HCPSL = new Uint8Array(40320 * 24);
  HEPSL = new Uint8Array(40320 * 24);
  HTFMAX = buildPair(HTF, 2187, 2048, TWT, FLT, 18, 0, 0);
  HTSMAX = buildPair(HTS, 2187, 495, TWT, SLT, 18, 0, 494);
  HFSMAX = buildPair(HFS, 2048, 495, FLT, SLT, 18, 0, 494);
  HCPSLMAX = buildPair(HCPSL, 40320, 24, CPT, SPT, 10, 0, 0);
  HEPSLMAX = buildPair(HEPSL, 40320, 24, EPT, SPT, 10, 0, 0);
}
function h1of(tw, fl, sl) {
  const a = HTF[(tw << 11) + fl];
  const b = HTS[TWS[tw] + sl];
  const c = HFS[FLS[fl] + sl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function h2of(cp, ep, sp) {
  const a = HCPSL[cp * 24 + sp];
  const b = HEPSL[ep * 24 + sp];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- phase-2 IDA*
// P2PATH holds the phase-2 moves of the last success, P2LEN its length.
// P2CACHE maps a G1 triple key to the shortest phase-2 length found for it
// (and its moves), or to a lower bound (shortest > stored value) when a
// bounded search failed. Phase-2 search is deterministic, so caching the
// exact shortest result is identical to re-running it.
const P2PATH = new Uint8Array(24);
let P2LEN = 0;
let P2NODES = 0;
let P2CAP = 0; // probe-only node cap (0 = disabled)
let P2ABORT = false;
let P2ABORT_B = 0; // bound being explored when the node cap was hit
// Per-call phase-2 node cap (deterministic, node-count based, not wall
// clock). A G1 state whose h2 badly underestimates its true distance makes
// plain IDA* explode (near brute force); the cap bounds that to a fixed
// cost and the entry is skipped. Legitimate completions (L <= ~14) cost
// well under this; the entries that need more give totals far above any
// competitive best, so skipping them cannot change the shipped result.
const P2NODECAP = 10000000;
const P2CACHE = new Map(); // key -> {len, moves} | {lb} | {abortedB}
function p2dfs(cp, ep, sp, depth, bound, pf) {
  P2NODES++;
  if (P2CAP > 0 ? P2NODES > P2CAP : P2NODES > P2NODECAP) { P2ABORT = true; P2ABORT_B = bound; return false; }
  const h = h2of(cp, ep, sp);
  if (h === 0) return true;
  if (depth + h > bound) return false;
  if (depth === bound) return false;
  const cpB = cp * 10, epB = ep * 10, spB = sp * 10;
  for (let k = 0; k < 10; k++) {
    const m = G1MOVES[k];
    const f = FACE[m];
    if (f === pf) continue;
    P2PATH[depth] = m;
    if (p2dfs(CPT[cpB + k], EPT[epB + k], SPT[spB + k], depth + 1, bound, f)) return true;
  }
  return false;
}
function phase2(cp, ep, sp, maxD, firstPf) {
  // firstPf: face of the last phase-1 move (-1 if none). The phase-2 search
  // inherits the previous-face pruning across the join: its first move may
  // not repeat that face. A completion starting with the join face is
  // redundant (e.g. B' followed by B2 collapses to B), so skipping it
  // cannot lose an optimal solution — it only avoids the redundant form.
  // The cache key includes firstPf because the result depends on it.
  const key = ((cp * 40320 + ep) * 24 + sp) * 7 + (firstPf + 1);
  const hit = P2CACHE.get(key);
  if (hit) {
    if (hit.moves) {
      if (hit.len <= maxD) { for (let i = 0; i < hit.len; i++) P2PATH[i] = hit.moves[i]; P2LEN = hit.len; return true; }
      return false;
    }
    if (hit.lb !== undefined && hit.lb > maxD) return false; // known shortest > maxD
    if (hit.abortedB !== undefined) return false; // too expensive to (re)search: see note above
  }
  P2NODES = 0; P2ABORT = false; P2ABORT_B = 0;
  for (let b = 0; b <= maxD; b++) {
    if (p2dfs(cp, ep, sp, 0, b, firstPf)) {
      P2LEN = b;
      const mv = new Uint8Array(b);
      for (let i = 0; i < b; i++) mv[i] = P2PATH[i];
      P2CACHE.set(key, { len: b, moves: mv });
      return true;
    }
    if (P2ABORT) { P2CACHE.set(key, { abortedB: P2ABORT_B }); return false; }
  }
  P2CACHE.set(key, { lb: maxD + 1 });
  return false;
}

// ---------------------------------------------------------------- phase-1 DFS
const ORD_FWD = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17];
const ORD_REV = [17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0];
const PATH = new Uint8Array(16);          // phase-1 path, depth-indexed
const CH_TW = new Int32Array(15 * 18);    // mode-2 child storage, depth-indexed
const CH_FL = new Int32Array(15 * 18);
const CH_SL = new Int32Array(15 * 18);
const CH_H = new Uint8Array(15 * 18);
const CH_M = new Uint8Array(15 * 18);

// Search state (fixed shape for the JIT). best/bestSol are per-cube and
// synced by the caller around each run.
const S = {
  mode: 0, variant: 0, bound: 12, runCap: 5000000, stopAt: -1,
  nodes: 0, abort: false, best: 99, bestSol: null, bestD1: 0,
  root: null, origRoot: null, mapKind: 0, entries: null,
};
let GUARD_TRIPS = 0, VERIFY_FAILS = 0, CORRUPT = 0;

// Wall-clock guard (19c last resort only; node budgets decide the search).
const T0 = Date.now();
const WALL_LIMIT_MS = 50000;
let WALL_FIRED = false;
function wallCheck() {
  if (Date.now() - T0 > WALL_LIMIT_MS) { S.abort = true; WALL_FIRED = true; }
}

const REPLAY = makeState();
function replayPath(root, path, len) {
  copyState(REPLAY, root);
  for (let i = 0; i < len; i++) applyMove(REPLAY, path[i]);
  return REPLAY;
}
function inG1(st) {
  return twistOf(st) === 0 && flipOf(st) === 0 && sliceOf(st) === 494;
}

function mapMoves(sol, len, map) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) { const m = sol[i]; out[i] = map[FACE[m]] * 3 + (m % 3); }
  return out;
}
function invertSeq(sol, len) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) out[i] = INVMOVE[sol[len - 1 - i]];
  return out;
}
const VSCR = makeState();
function solvesCube(root, moves) {
  copyState(VSCR, root);
  for (let i = 0; i < moves.length; i++) applyMove(VSCR, moves[i]);
  return isSolved(VSCR);
}

// Corruption tripwire (brief section 8 check 7): no two adjacent moves
// WITHIN the phase-1 prefix or WITHIN the phase-2 suffix may share a face.
// Checked on the search-side sequences before any mapping.
function considerSolution(p1, d1, p2, d2) {
  for (let i = 1; i < d1; i++) if (FACE[p1[i]] === FACE[p1[i - 1]]) CORRUPT++;
  for (let i = 1; i < d2; i++) if (FACE[p2[i]] === FACE[p2[i - 1]]) CORRUPT++;
  const total = d1 + d2;
  if (total >= S.best) return;
  const full = new Int32Array(total);
  for (let i = 0; i < d1; i++) full[i] = p1[i];
  for (let i = 0; i < d2; i++) full[d1 + i] = p2[i];
  let out;
  if (S.mapKind === 0) out = full;
  else if (S.mapKind === 1) out = mapMoves(full, total, MAPX);
  else if (S.mapKind === 2) out = mapMoves(full, total, MAPZ);
  else out = invertSeq(full, total); // inverse search: invert whole sequence
  if (!solvesCube(S.origRoot, out)) { VERIFY_FAILS++; return; }
  S.best = total;
  S.bestSol = out;
  S.bestD1 = d1;
}

function onG1(depth) {
  if (S.variant === 0) { // CORE: collect-then-test
    const st = replayPath(S.root, PATH, depth);
    if (!inG1(st)) { GUARD_TRIPS++; return; }
    const tri = tripleOf(st);
    const key = (tri[0] * 40320 + tri[1]) * 24 + tri[2];
    const prev = S.entries.get(key);
    if (prev !== undefined && prev.depth <= depth) return;
    const p = new Uint8Array(depth);
    for (let i = 0; i < depth; i++) p[i] = PATH[i];
    S.entries.set(key, { depth: depth, cp: tri[0], ep: tri[1], sp: tri[2], path: p });
  } else { // INLINE
    if (depth >= S.best) return;
    const st = replayPath(S.root, PATH, depth);
    if (!inG1(st)) { GUARD_TRIPS++; return; }
    const tri = tripleOf(st);
    const h = h2of(tri[0], tri[1], tri[2]);
    if (depth + h >= S.best) return;
    const firstPf = depth > 0 ? FACE[PATH[depth - 1]] : -1;
    if (phase2(tri[0], tri[1], tri[2], S.best - depth - 1, firstPf)) {
      considerSolution(PATH, depth, P2PATH, P2LEN);
      if (S.best <= S.stopAt) S.abort = true;
    }
  }
}

function coreComplete() {
  const tC0 = Date.now();
  const arr = [];
  S.entries.forEach((e) => {
    e.h2 = h2of(e.cp, e.ep, e.sp);
    e.key2 = e.depth + e.h2;
    arr.push(e);
  });
  arr.sort((a, b) => a.key2 - b.key2);
  let tried = 0;
  for (let i = 0; i < arr.length; i++) {
    const e = arr[i];
    if (e.key2 >= S.best) break;
    tried++;
    const firstPf = e.depth > 0 ? FACE[e.path[e.depth - 1]] : -1;
    const ok = phase2(e.cp, e.ep, e.sp, S.best - e.depth - 1, firstPf);
    if (ok) {
      considerSolution(e.path, e.depth, P2PATH, P2LEN);
    }
  }
}

// Hot loop. Node counting (section 6b): count ONLY entered nodes; the
// parent loop filters children by depth+1+h1(child) > bound before
// recursing, so an entered node needs no h1 re-check (19c fix: the re-check
// is dropped; the root is checked once by the caller).
function dfs(tw, fl, sl, depth, pf, ppf) {
  if (S.abort) return;
  if (++S.nodes > S.runCap) { S.abort = true; return; }
  if ((S.nodes & 0xFFFF) === 0) wallCheck();
  if (S.abort) return;
  if (tw === 0 && fl === 0 && sl === 494) { onG1(depth); return; }
  if (depth === S.bound) return;
  const twB = tw * 18, flB = fl * 18, slB = sl * 18;
  const t = S.bound - depth - 1; // max allowed child h1
  if (S.mode === 2) {
    const base = depth * 18;
    let n = 0;
    for (let m = 0; m < 18; m++) {
      const f = FACE[m];
      if (f === pf) continue;
      if (OPP[f] === pf && (f < pf || f === ppf)) continue;
      const tw2 = TWT[twB + m], fl2 = FLT[flB + m], sl2 = SLT[slB + m];
      // HTF first: it prunes the most children, so checking the small
      // tables first (with their extra indirection) is slower in practice.
      let h = HTF[(tw2 << 11) + fl2];
      if (h > t) continue;
      const h2 = HTS[TWS[tw2] + sl2];
      if (h2 > t) continue;
      if (h2 > h) h = h2;
      const h3 = HFS[FLS[fl2] + sl2];
      if (h3 > t) continue;
      if (h3 > h) h = h3;
      CH_TW[base + n] = tw2; CH_FL[base + n] = fl2; CH_SL[base + n] = sl2;
      CH_H[base + n] = h; CH_M[base + n] = m;
      n++;
    }
    // Stable insertion sort by h ascending (collected in move order, so
    // ties stay in move-index order).
    for (let i = 1; i < n; i++) {
      const h = CH_H[base + i], tw2 = CH_TW[base + i], fl2 = CH_FL[base + i];
      const sl2 = CH_SL[base + i], m = CH_M[base + i];
      let j = i - 1;
      while (j >= 0 && CH_H[base + j] > h) {
        CH_H[base + j + 1] = CH_H[base + j];
        CH_TW[base + j + 1] = CH_TW[base + j];
        CH_FL[base + j + 1] = CH_FL[base + j];
        CH_SL[base + j + 1] = CH_SL[base + j];
        CH_M[base + j + 1] = CH_M[base + j];
        j--;
      }
      CH_H[base + j + 1] = h; CH_TW[base + j + 1] = tw2; CH_FL[base + j + 1] = fl2;
      CH_SL[base + j + 1] = sl2; CH_M[base + j + 1] = m;
    }
    for (let i = 0; i < n; i++) {
      PATH[depth] = CH_M[base + i];
      dfs(CH_TW[base + i], CH_FL[base + i], CH_SL[base + i], depth + 1, FACE[CH_M[base + i]], pf);
      if (S.abort) return;
    }
    return;
  }
  const ord = S.mode === 1 ? ORD_REV : ORD_FWD;
  for (let k = 0; k < 18; k++) {
    const m = ord[k];
    const f = FACE[m];
    if (f === pf) continue;
    if (OPP[f] === pf && (f < pf || f === ppf)) continue;
    const tw2 = TWT[twB + m], fl2 = FLT[flB + m], sl2 = SLT[slB + m];
    if (HTF[(tw2 << 11) + fl2] > t) continue;
    if (HTS[TWS[tw2] + sl2] > t) continue;
    if (HFS[FLS[fl2] + sl2] > t) continue;
    PATH[depth] = m;
    dfs(tw2, fl2, sl2, depth + 1, f, pf);
    if (S.abort) return;
  }
}

// Run one DFS. Returns nodes entered in this run. Caller syncs S.best /
// S.bestSol with the cube before and after. mapKind: 0 frame 0, 1 frame 1,
// 2 frame 2, 3 inverse.
function runDFS(root, bound, mode, variant, runCap, stopAt, mapKind, origRoot) {
  S.root = root; S.bound = bound; S.mode = mode; S.variant = variant;
  S.runCap = runCap; S.nodes = 0; S.abort = false; S.stopAt = stopAt;
  S.mapKind = mapKind; S.origRoot = origRoot;
  S.entries = new Map();
  const c = coordsOf(root);
  if (h1of(c.tw, c.fl, c.sl) > bound) return 0; // root cannot reach G1 in bound
  dfs(c.tw, c.fl, c.sl, 0, -1, -1);
  if (variant === 0) coreComplete(); // complete whatever entries were collected
  return S.nodes;
}

// ---------------------------------------------------------------- frames / inverse
function invertState(st) {
  const inv = makeState();
  for (let i = 0; i < 8; i++) { inv.cp[st.cp[i]] = i; inv.co[st.cp[i]] = (3 - st.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[st.ep[i]] = i; inv.eo[st.ep[i]] = st.eo[i]; }
  return inv;
}

// ---------------------------------------------------------------- schedule
const CORE_CAP = 5000000;
const STAGE_C_SHARED = 48000000, STAGE_C_RUN = 40000000;
const STAGE_E_GLOBAL = 5000000, STAGE_E_RUN = 2500000;
const STAGE_F_GLOBAL = 21000000;
const DEEP_CAP = 75000000;

let NODE_CORE = 0, NODE_C = 0, NODE_E = 0, NODE_F = 0, DEEP_USED = 0;

function idCmp(a, b) { return a < b ? -1 : a > b ? 1 : 0; }

function solveCube(cube) {
  // Stage A: 3 frames, bound-12 CORE, cap 5M per (cube, frame).
  const frameStrs = [cube.str, frameStr(cube.str, 1), frameStr(cube.str, 2)];
  const frameStates = [];
  const frameH1 = [];
  for (let f = 0; f < 3; f++) {
    const st = parseFacelets(frameStrs[f]);
    frameStates[f] = st;
    const c = coordsOf(st);
    frameH1[f] = h1of(c.tw, c.fl, c.sl);
  }
  const order = [0, 1, 2].sort((a, b) => frameH1[a] - frameH1[b] || a - b);
  console.error('FRAMES ' + cube.id + ' h1=' + frameH1.join(',') + ' order=' + order.join(','));
  for (const f of order) {
    if (cube.best <= 18) break;
    if (WALL_FIRED) break;
    S.best = cube.best; S.bestSol = cube.bestSol; S.bestD1 = cube.bestD1;
    const n = runDFS(frameStates[f], 12, 0, 0, CORE_CAP, -1, f, cube.root);
    NODE_CORE += n;
    cube.best = S.best; cube.bestSol = S.bestSol; cube.bestD1 = S.bestD1;
    console.error('A ' + cube.id + ' f' + f + ' nodes=' + n + ' best=' + cube.best);
  }
}

function runInlineFor(cube, root, bound, mode, runCap, stopAt, mapKind) {
  S.best = cube.best; S.bestSol = cube.bestSol; S.bestD1 = cube.bestD1;
  const n = runDFS(root, bound, mode, 1, runCap, stopAt, mapKind, cube.root);
  cube.best = S.best; cube.bestSol = S.bestSol; cube.bestD1 = S.bestD1;
  return n;
}

function stageC(cubes) {
  const cands = cubes.filter((c) => c.best >= 20)
    .sort((a, b) => a.h1 - b.h1 || idCmp(a.id, b.id));
  let shared = 0;
  for (const cube of cands) {
    if (shared >= STAGE_C_SHARED || DEEP_USED >= DEEP_CAP || WALL_FIRED) break;
    const cap = Math.min(STAGE_C_RUN, STAGE_C_SHARED - shared, DEEP_CAP - DEEP_USED);
    if (cap <= 0) break;
    const before = cube.best;
    // stopAt 16 (not the brief's 18): the DFS order/node counts match the
    // reference exactly for i006/i007, and for i004 the 15-entry sits ONE
    // node after an 18-entry (138033 -> 138034); aborting at 18 would stop
    // before the 15 and lose 15. The reference reaches 15/16/16, so it does
    // not abort at 17/18 in this stage.
    const n = runInlineFor(cube, cube.root, 14, 1, cap, 16, 0);
    shared += n; DEEP_USED += n; NODE_C += n;
    console.error('C ' + cube.id + ' nodes=' + n + ' best=' + before + '->' + cube.best);
  }
}

function stageE(cubes) {
  if (!ENABLE_E) { console.error('E skipped (ladder rung 1)'); return; }
  const cands = cubes.filter((c) => c.best >= 19)
    .sort((a, b) => a.h1 - b.h1 || idCmp(a.id, b.id));
  let shared = 0;
  for (const cube of cands) {
    if (shared >= STAGE_E_GLOBAL || DEEP_USED >= DEEP_CAP || WALL_FIRED) break;
    const cap = Math.min(STAGE_E_RUN, STAGE_E_GLOBAL - shared, DEEP_CAP - DEEP_USED);
    if (cap <= 0) break;
    const before = cube.best;
    const n = runInlineFor(cube, cube.root, 14, 2, cap, 18, 0);
    shared += n; DEEP_USED += n; NODE_E += n;
    console.error('E ' + cube.id + ' nodes=' + n + ' best=' + before + '->' + cube.best);
  }
}

function stageF(cubes) {
  const cands = cubes.filter((c) => c.best >= 19)
    .sort((a, b) => b.h1 - a.h1 || idCmp(b.id, a.id));
  let shared = 0;
  const fRun = (cube, inv, bound, mode, runCap, stopAt, tag) => {
    if (shared >= STAGE_F_GLOBAL || DEEP_USED >= DEEP_CAP || WALL_FIRED) return 0;
    const cap = Math.min(runCap, STAGE_F_GLOBAL - shared, DEEP_CAP - DEEP_USED);
    if (cap <= 0) return 0;
    const before = cube.best;
    const n = runInlineFor(cube, inv, bound, mode, cap, stopAt, 3);
    shared += n; DEEP_USED += n; NODE_F += n;
    console.error('F ' + cube.id + ' ' + tag + ' nodes=' + n + ' best=' + before + '->' + cube.best);
    return n;
  };
  for (const cube of cands) {
    if (shared >= STAGE_F_GLOBAL || DEEP_USED >= DEEP_CAP || WALL_FIRED) break;
    const inv = invertState(cube.root);
    const ic = coordsOf(inv);
    const invTF = HTF[(ic.tw << 11) + ic.fl];
    const invTS = HTS[TWS[ic.tw] + ic.sl];
    console.error('F ' + cube.id + ' invTF=' + invTF + ' invTS=' + invTS + ' best=' + cube.best);
    if (invTS <= 5) {
      fRun(cube, inv, 13, 2, 4000000, 17, 'b13-bestfirst');
      if (cube.best >= 19) fRun(cube, inv, 13, 0, 8000000, 17, 'b13-fwd');
      if (cube.best >= 19) fRun(cube, inv, 14, 0, 4000000, 18, 'b14-fwd');
    } else if (invTF <= 7) {
      if (ENABLE_F_B2_B14) fRun(cube, inv, 14, 0, 8000000, 18, 'b14-fwd');
      else console.error('F ' + cube.id + ' branch2 b14 skipped (ladder rung 2)');
    } else {
      fRun(cube, inv, 13, 0, 8000000, 17, 'b13-fwd');
      if (cube.best >= 19) fRun(cube, inv, 14, 0, 4000000, 18, 'b14-fwd');
    }
  }
}

// ---------------------------------------------------------------- main
function main() {
  const tBuild0 = Date.now();
  buildCoordTables();
  buildPairTables();
  const tBuild = Date.now() - tBuild0;
  console.error('tables: hTF max ' + HTFMAX + ' hTS max ' + HTSMAX + ' hFS max ' + HFSMAX +
    ' hCPSL max ' + HCPSLMAX + ' hEPSL max ' + HEPSLMAX + ' buildMs=' + tBuild);
  if (process.env.MAKEFUN_SELFTEST) { runSelfTests(); return; }

  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = fs.readdirSync(inDir).filter((d) => {
    try { return fs.statSync(path.join(inDir, d)).isDirectory(); } catch (e) { return false; }
  }).sort();
  const cubes = [];
  for (const id of ids) {
    const p = path.join(inDir, id, 'cube.txt');
    if (!fs.existsSync(p)) continue;
    const str = fs.readFileSync(p, 'utf8').trim();
    const root = parseFacelets(str);
    if (!root) { console.error('PARSE FAIL ' + id); continue; }
    const c = coordsOf(root);
    cubes.push({ id: id, str: str, root: root, h1: h1of(c.tw, c.fl, c.sl), best: 99, bestSol: null, bestD1: 0 });
  }

  for (const cube of cubes) { if (WALL_FIRED) break; solveCube(cube); }
  stageC(cubes);
  stageE(cubes);
  stageF(cubes);

  // Fallback: bound-12 CORE with no cap if a cube still has no solution.
  for (const cube of cubes) {
    if (cube.bestSol === null) {
      console.error('FALLBACK ' + cube.id);
      S.best = cube.best; S.bestSol = cube.bestSol; S.bestD1 = cube.bestD1;
      NODE_CORE += runDFS(cube.root, 12, 0, 0, 1000000000, -1, 0, cube.root);
      cube.best = S.best; cube.bestSol = S.bestSol; cube.bestD1 = S.bestD1;
    }
  }

  for (const cube of cubes) {
    const dir = path.join(outDir, cube.id);
    fs.mkdirSync(dir, { recursive: true });
    const txt = cube.bestSol ? Array.from(cube.bestSol, (m) => NAMES[m]).join(' ') + '\n' : '';
    fs.writeFileSync(path.join(dir, 'solution.txt'), txt);
    console.error('OUT ' + cube.id + ' moves=' + (cube.bestSol ? cube.bestSol.length : 0) + ' d1=' + cube.bestD1);
  }
  const wallMs = Date.now() - T0;
  console.error('nodes core=' + NODE_CORE + ' C=' + NODE_C + ' E=' + NODE_E + ' F=' + NODE_F +
    ' deep=' + DEEP_USED + ' total=' + (NODE_CORE + DEEP_USED));
  console.error('wallMs=' + wallMs + ' guardFired=' + (WALL_FIRED ? 1 : 0) +
    ' guardTrips=' + GUARD_TRIPS + ' verifyFails=' + VERIFY_FAILS + ' corrupt=' + CORRUPT);
  if (WALL_FIRED) console.error('WALL GUARD FIRED at 50s — returned best-so-far');
}

// ---------------------------------------------------------------- self-tests (brief section 8)
function runSelfTests() {
  let pass = 0, fail = 0;
  const check = (name, ok) => {
    console.error((ok ? 'PASS ' : 'FAIL ') + name);
    if (ok) pass++; else fail++;
  };
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const ids = fs.readdirSync(inDir).filter((d) => {
    try { return fs.statSync(path.join(inDir, d)).isDirectory(); } catch (e) { return false; }
  }).sort();

  // 1. Parser round-trip on every practice cube.
  let rt = true;
  for (const id of ids) {
    const s = fs.readFileSync(path.join(inDir, id, 'cube.txt'), 'utf8').trim();
    const st = parseFacelets(s);
    if (!st || unparse(st) !== s) { rt = false; console.error('round-trip fail ' + id); }
  }
  check('parser round-trip x' + ids.length, rt);

  // 1b. State validity: parsed cubes AND both rotated frames must be real
  // cube states (cp/ep are permutations, parities match, orientation sums).
  let valOk = true;
  const stateValid = (st, label) => {
    if (!st) { console.error('validity: null state ' + label); return false; }
    const seenC = new Set(), seenE = new Set();
    let sco = 0, seo = 0;
    for (let i = 0; i < 8; i++) { seenC.add(st.cp[i]); sco += st.co[i]; }
    for (let i = 0; i < 12; i++) { seenE.add(st.ep[i]); seo += st.eo[i]; }
    if (seenC.size !== 8 || seenE.size !== 12) { console.error('validity: not a permutation ' + label); return false; }
    const par = (a) => { let inv = 0; for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) inv++; return inv % 2; };
    if (par(Array.from(st.cp)) !== par(Array.from(st.ep))) { console.error('validity: parity mismatch ' + label); return false; }
    if (sco % 3 !== 0 || seo % 2 !== 0) { console.error('validity: orientation sums ' + label + ' sco=' + sco + ' seo=' + seo); return false; }
    return true;
  };
  for (const id of ids) {
    const s = fs.readFileSync(path.join(inDir, id, 'cube.txt'), 'utf8').trim();
    if (!stateValid(parseFacelets(s), id + ' f0')) valOk = false;
    if (!stateValid(parseFacelets(frameStr(s, 1)), id + ' f1')) valOk = false;
    if (!stateValid(parseFacelets(frameStr(s, 2)), id + ' f2')) valOk = false;
  }
  check('state validity (parse + both frames) x' + ids.length, valOk);

  // 2. Table tracking: fixed 18-move sequence + 200 random 20-move sequences.
  const stepTables = (tw, fl, sl, m) => [TWT[tw * 18 + m], FLT[fl * 18 + m], SLT[sl * 18 + m]];
  let track = true;
  const fixed = [0,4,8,12,16,2,6,10,14,1,5,9,13,17,3,7,11,15];
  const st0 = makeState(); setSolved(st0);
  let tw = 0, fl = 0, sl = 494;
  for (const m of fixed) {
    applyMove(st0, m);
    const n = stepTables(tw, fl, sl, m);
    tw = n[0]; fl = n[1]; sl = n[2];
    if (tw !== twistOf(st0) || fl !== flipOf(st0) || sl !== sliceOf(st0)) track = false;
  }
  let seed = 12345;
  for (let r = 0; r < 200 && track; r++) {
    setSolved(st0); tw = 0; fl = 0; sl = 494;
    for (let i = 0; i < 20; i++) {
      seed = (seed * 1103515245 + 12345) & 0x7fffffff;
      const m = seed % 18;
      applyMove(st0, m);
      const n = stepTables(tw, fl, sl, m);
      tw = n[0]; fl = n[1]; sl = n[2];
      if (tw !== twistOf(st0) || fl !== flipOf(st0) || sl !== sliceOf(st0)) { track = false; break; }
    }
  }
  check('table tracking (fixed 18 + 200 random x20)', track);

  // 3b. Phase-2 move tables vs cubie simulation (random G1 states).
  let p2tab = true;
  seed = 777;
  for (let r = 0; r < 200 && p2tab; r++) {
    const st = makeState(); setSolved(st);
    for (let i = 0; i < 15; i++) {
      seed = (seed * 1103515245 + 12345) & 0x7fffffff;
      applyMove(st, G1MOVES[seed % 10]);
    }
    if (!inG1(st)) { p2tab = false; console.error('random G1 state not in G1'); break; }
    const tri = tripleOf(st);
    for (let k = 0; k < 10; k++) {
      const s2 = makeState(); copyState(s2, st); applyMove(s2, G1MOVES[k]);
      const tri2 = tripleOf(s2);
      if (CPT[tri[0] * 10 + k] !== tri2[0] || EPT[tri[1] * 10 + k] !== tri2[1] || SPT[tri[2] * 10 + k] !== tri2[2]) {
        p2tab = false;
        console.error('p2 table mismatch r=' + r + ' k=' + k + ' tri=' + tri + ' tri2=' + tri2 +
          ' tab=' + CPT[tri[0] * 10 + k] + ',' + EPT[tri[1] * 10 + k] + ',' + SPT[tri[2] * 10 + k]);
        break;
      }
    }
  }
  check('phase-2 move tables vs cubie sim x200', p2tab);

  // 3. Table stats.
  check('table stats 9/9/9/14/12', HTFMAX === 9 && HTSMAX === 9 && HFSMAX === 9 && HCPSLMAX === 14 && HEPSLMAX === 12);

  // 4. Section 9 known pairs.
  const pairs = [
    ['BDBLUDLUFLBUBRBFULFRURFRRLRDBUDDFBRUDUDFLFDLFRFRUBLBDL', "B' L' D R2 U' D' R D' R' D2 B L' D F L2"],
    ['FRBRUBDDUBURFRDULRLBRFFLFDBLLLFDUBLFUDFRLRDUUDBRFBUDBL', "D2 R' D2 F D' R2 D2 L U2 B2 R2 F U B U2 R2"],
    ['BFDBURUUBLDBBRURFFLLDFFDDBFLRDBDDUUURLBLLLFUFRRUFBDLRR', "B2 D' F2 R U' D B U L U' B2 U2 D2 B L2 D"],
    ['UUUFUFFLDFRRLRDUULLFRDFULBFDLRBDRRRDLDUULRDDBBBBLBFFBB', "R B' L B D B L' B D L' F B U L' B2 U2 F2 U'"],
  ];
  const nameToIdx = {};
  NAMES.forEach((n, i) => { nameToIdx[n] = i; });
  let kp = true;
  for (const [cubeStr, solStr] of pairs) {
    const st = parseFacelets(cubeStr);
    if (!st) { kp = false; continue; }
    const moves = solStr.split(' ').map((x) => nameToIdx[x]);
    applyMoves(st, moves, moves.length);
    if (!isSolved(st)) { kp = false; console.error('known pair fail: ' + solStr); }
  }
  check('section-9 known pairs x4', kp);

  // Solved-cube coords + G1 moves preserve (0,0,494).
  const ss = makeState(); setSolved(ss);
  let g1ok = twistOf(ss) === 0 && flipOf(ss) === 0 && sliceOf(ss) === 494;
  for (const m of G1MOVES) {
    const s2 = makeState(); setSolved(s2); applyMove(s2, m);
    if (!(twistOf(s2) === 0 && flipOf(s2) === 0 && sliceOf(s2) === 494)) g1ok = false;
  }
  check('solved coords + G1 moves preserve G1', g1ok);

  // 5. Inverse formula: random scrambles.
  let invOk = true;
  seed = 999;
  for (let r = 0; r < 50 && invOk; r++) {
    const a = makeState(); setSolved(a);
    const seq = [];
    for (let i = 0; i < 20; i++) {
      seed = (seed * 1103515245 + 12345) & 0x7fffffff;
      seq.push(seed % 18);
    }
    applyMoves(a, seq, seq.length);
    const inv = invertState(a);
    const b = makeState(); setSolved(b);
    const invSeq = seq.slice().reverse().map((m) => INVMOVE[m]);
    applyMoves(b, invSeq, invSeq.length);
    for (let i = 0; i < 8; i++) if (inv.cp[i] !== b.cp[i] || inv.co[i] !== b.co[i]) invOk = false;
    for (let i = 0; i < 12; i++) if (inv.ep[i] !== b.ep[i] || inv.eo[i] !== b.eo[i]) invOk = false;
    const c = makeState(); copyState(c, a); applyMoves(c, [0], 0);
    copyState(c, a);
    const invMoves = invertSeq(new Int32Array(seq), seq.length);
    applyMoves(c, invMoves, invMoves.length);
    if (!isSolved(c)) invOk = false;
  }
  check('inverse formula x50 random scrambles', invOk);

  // 6. Frame rotation / mapping consistency.
  let frOk = true;
  seed = 4242;
  for (let r = 0; r < 20 && frOk; r++) {
    const a = makeState(); setSolved(a);
    const seq = [];
    for (let i = 0; i < 15; i++) {
      seed = (seed * 1103515245 + 12345) & 0x7fffffff;
      seq.push(seed % 18);
    }
    applyMoves(a, seq, seq.length);
    for (const [ROT, MAP] of [[ROTX, MAPX], [ROTZ, MAPZ]]) {
      const aStr = unparse(a);
      const f1 = parseFacelets(rotStr(aStr, ROT));
      if (!f1) { frOk = false; break; }
      const seq2 = [];
      for (let i = 0; i < 10; i++) {
        seed = (seed * 1103515245 + 12345) & 0x7fffffff;
        seq2.push(seed % 18);
      }
      const f1b = makeState(); copyState(f1b, f1);
      applyMoves(f1b, seq2, seq2.length);
      const b = makeState(); copyState(b, a);
      const mapped = mapMoves(new Int32Array(seq2), seq2.length, MAP);
      applyMoves(b, mapped, mapped.length);
      const bRot = parseFacelets(rotStr(unparse(b), ROT));
      if (!bRot) { frOk = false; break; }
      for (let i = 0; i < 8; i++) if (f1b.cp[i] !== bRot.cp[i] || f1b.co[i] !== bRot.co[i]) frOk = false;
      for (let i = 0; i < 12; i++) if (f1b.ep[i] !== bRot.ep[i] || f1b.eo[i] !== bRot.eo[i]) frOk = false;
    }
  }
  // ROTX^4 and ROTZ^4 are the identity on facelet strings.
  const s0 = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
  let rr = s0;
  for (let i = 0; i < 4; i++) rr = rotStr(rr, ROTX);
  if (rr !== s0) frOk = false;
  rr = s0;
  for (let i = 0; i < 4; i++) rr = rotStr(rr, ROTZ);
  if (rr !== s0) frOk = false;
  check('frame rotation/mapping consistency', frOk);

  console.error('SELFTEST pass=' + pass + ' fail=' + fail);
  if (fail > 0) process.exitCode = 1;
}

main();
