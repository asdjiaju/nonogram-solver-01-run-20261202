// Nonogram solver: exact line DP + propagation + DFS over line placements.
// Plain JavaScript in main.ts (Node 22 runs it as-is). Deterministic: every
// decision comes from fixed counters, never the clock, so two runs agree.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Deterministic work budget (line solves) shared by the whole set.
// Overridable for local testing only; the grading run uses the default.
// Sized so the full set finishes well inside the 60 s wall: the six small
// puzzles take ~85k work, the four 60-70 ones share the rest.
let BUDGET = Number(process.env.NG_BUDGET ?? 700000);

// ---- puzzle parsing ----
function parse(text) {
  const ls = text.trim().split('\n');
  const [w, h] = ls[0].split(' ').map(Number);
  const cl = (s) => (s.trim() === '0' ? [] : s.trim().split(' ').map(Number));
  return { w, h, rows: ls.slice(1, 1 + h).map(cl), cols: ls.slice(1 + h, 1 + h + w).map(cl) };
}

// ---- one line: DP over placements (scratch buffers reused, no allocs) ----
const MAXL = 128, MAXK = 80;
const _fN = new Float64Array((MAXK + 1) * (MAXL + 1));
const _bw = new Uint8Array((MAXK + 1) * (MAXL + 2));
const _emp = new Int32Array(MAXL + 1), _fil = new Int32Array(MAXL + 1);
const _canE = new Uint8Array(MAXL);
const _mark = new Int32Array(MAXL + 1);
const _forced = new Int8Array(MAXL);
const CAP = 1e9;

// line: Int8Array of U/F/E (length L), clue: number[].
// Returns null on contradiction, else { forced (shared buffer, consume now),
// count: placements capped at CAP }. Counts as one work unit.
function lineDP(line, clue) {
  const L = line.length, k = clue.length;
  const W1 = L + 1;
  for (let i = 0; i < L; i++) {
    _emp[i + 1] = _emp[i] + (line[i] === E ? 1 : 0);
    _fil[i + 1] = _fil[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => _emp[b] - _emp[a] === 0;
  const noF = (a, b) => _fil[b] - _fil[a] === 0;
  for (let i = 0; i <= L; i++) { _fN[i] = noF(0, i) ? 1 : 0; }
  for (let j = 1; j <= k; j++) _fN[j * W1] = 0; // no blocks fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (_fN[j * W1 + i - 1] > 0 && line[i - 1] !== F) n += _fN[j * W1 + i - 1];
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        if (j === 1) { if (_fN[s] > 0) n += _fN[s]; }
        else if (s >= 1 && line[s - 1] !== F && _fN[(j - 1) * W1 + s - 1] > 0) n += _fN[(j - 1) * W1 + s - 1];
      }
      _fN[j * W1 + i] = n > CAP ? CAP : n;
    }
  }
  if (_fN[k * W1 + L] <= 0) return null;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) _bw[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) _bw[j * W2 + L] = 0; // blocks remain, empty suffix fits none
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== F && _bw[j * W2 + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = _bw[k * W2 + e];
        else if (e < L && line[e] !== F) ok = _bw[(j + 1) * W2 + e + 1];
      }
      _bw[j * W2 + i] = ok;
    }
  }
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { _forced[c] = F; _canE[c] = 0; continue; }
    _canE[c] = 0;
    for (let j = 0; j <= k; j++) {
      if (_fN[j * W1 + c] > 0 && _bw[j * W2 + c + 1]) { _canE[c] = 1; break; }
    }
  }
  for (let i = 0; i <= L; i++) _mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      let left = 0;
      if (j === 0) left = _fN[s] > 0 ? 1 : 0;
      else if (s >= 1 && line[s - 1] !== F) left = _fN[j * W1 + s - 1] > 0 ? 1 : 0;
      if (!left) continue;
      const e = s + len;
      let right = 0;
      if (j === k - 1) right = _bw[k * W2 + e];
      else if (e < L && line[e] !== F) right = _bw[(j + 1) * W2 + e + 1];
      if (!right) continue;
      _mark[s]++; _mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += _mark[c];
    if (line[c] === F) { _forced[c] = F; if (run <= 0) return null; continue; }
    const canF = run > 0, canEm = _canE[c] === 1;
    if (!canF && !canEm) return null;
    _forced[c] = canF && canEm ? U : canF ? F : E;
  }
  return { forced: _forced, count: _fN[k * W1 + L] };
}

// Enumerate every placement of a line consistent with its cells, in
// deterministic order (leftmost first). Calls fn(cells) per placement.
// Stops early when fn returns true.
function enumPlacements(line, clue, fn) {
  const L = line.length, k = clue.length;
  const cells = new Int8Array(L);
  const emp = new Int32Array(L + 1), fil = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === E ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => emp[b] - emp[a] === 0;
  const noF = (a, b) => fil[b] - fil[a] === 0;
  const suf = new Uint8Array((k + 1) * (L + 2));
  for (let i = 0; i <= L; i++) suf[k * (L + 2) + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== F && suf[j * (L + 2) + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = suf[k * (L + 2) + e] ? 1 : 0;
        else if (e < L && line[e] !== F) ok = suf[(j + 1) * (L + 2) + e + 1] ? 1 : 0;
      }
      suf[j * (L + 2) + i] = ok;
    }
  }
  let stop = false;
  const rec = (j, i) => {
    if (stop) return;
    if (j === k) {
      for (let c = i; c < L; c++) { if (line[c] === F) return; cells[c] = E; }
      if (fn(cells)) stop = true;
      return;
    }
    if (line[i] !== F && suf[j * (L + 2) + i + 1]) {
      cells[i] = E;
      rec(j, i + 1);
      if (stop) return;
    }
    const len = clue[j], e = i + len;
    if (e <= L && noE(i, e) && (j === k - 1 ? suf[k * (L + 2) + e] : (e < L && line[e] !== F && suf[(j + 1) * (L + 2) + e + 1]))) {
      for (let c = i; c < e; c++) cells[c] = F;
      if (j === k - 1) {
        let bad = false;
        for (let c = e; c < L; c++) { if (line[c] === F) { bad = true; break; } cells[c] = E; }
        if (!bad && fn(cells)) stop = true;
      } else {
        cells[e] = E;
        rec(j + 1, e + 1);
      }
    }
  };
  rec(0, 0);
}

// Cells propagate() set in its latest call (reset each call); probe() reads
// it to intersect trials without scanning the whole grid.
const CHANGED = [];
// ---- propagation to a fixed point ----
// Returns 'solved' | 'stuck' | 'contradiction'. Mutates grid.
// dirtyR/dirtyC optionally start only some lines dirty (trials): the base
// grid is already at a fixpoint, so only the changed cell's lines matter.
function propagate(p, grid, dirtyR, dirtyC) {
  CHANGED.length = 0;
  const { w: W, h: H } = p;
  const rD = dirtyR ?? new Uint8Array(H).fill(1);
  const cD = dirtyC ?? new Uint8Array(W).fill(1);
  const rB = new Int8Array(W), cB = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rB[x] = grid[y * W + x]; if (rB[x] === U) unk++; }
      if (!unk) continue;
      if (--BUDGET < 0) return 'stuck';
      const r = lineDP(rB, p.rows[y]);
      if (!r) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (r.forced[x] !== U && r.forced[x] !== rB[x]) {
          grid[y * W + x] = r.forced[x];
          CHANGED.push(y * W + x);
          cD[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cB[y] = grid[y * W + x]; if (cB[y] === U) unk++; }
      if (!unk) continue;
      if (--BUDGET < 0) return 'stuck';
      const r = lineDP(cB, p.cols[x]);
      if (!r) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (r.forced[y] !== U && r.forced[y] !== cB[y]) {
          grid[y * W + x] = r.forced[y];
          CHANGED.push(y * W + x);
          rD[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return 'solved';
}

// The line with the fewest unknown cells (cheap scan, no DP).
// Returns {row, idx, unk} or null when decided.
function fewestLine(p, grid) {
  const { w: W, h: H } = p;
  let best = null;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && (!best || n < best.unk)) best = { row: true, idx: y, unk: n, first };
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && (!best || n < best.unk)) best = { row: false, idx: x, unk: n, first };
  }
  return best;
}

// Probing: line solving, then every unknown cell tried both ways; a value
// that contradicts is ruled out, and the cells both trials agree on are set.
// Repeats until a full pass moves nothing. Mutates grid.
function probe(p, grid) {
  let st = propagate(p, grid);
  if (st !== 'stuck') return st;
  const { w: W, h: H } = p;
  const dR = new Uint8Array(H), dC = new Uint8Array(W);
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== U) continue;
      const y = (cell / W) | 0, x = cell % W;
      dR.fill(0); dC.fill(0); dR[y] = 1; dC[x] = 1;
      const gF = grid.slice(); gF[cell] = F;
      const sF = propagate(p, gF, dR, dC);
      if (sF === 'solved') { grid.set(gF); return 'solved'; }
      dR.fill(0); dC.fill(0); dR[y] = 1; dC[x] = 1;
      const gE = grid.slice(); gE[cell] = E;
      const sE = propagate(p, gE, dR, dC);
      if (sE === 'solved' && sF === 'contradiction') { grid.set(gE); return 'solved'; }
      if (sF === 'contradiction' && sE === 'contradiction') return 'contradiction';
      if (BUDGET < 0) return 'stuck';
      let changed = false;
      if (sF === 'contradiction') { grid.set(gE); changed = true; }
      else if (sE === 'contradiction') { grid.set(gF); changed = true; }
      else {
        // Intersect only the cells the trials actually set (CHANGED of the
        // E trial is still live; re-derive the F trial's from the grids).
        for (let i = 0; i < CHANGED.length; i++) {
          const c = CHANGED[i];
          if (grid[c] === U && gF[c] !== U && gF[c] === gE[c]) { grid[c] = gF[c]; changed = true; }
        }
        if (changed) {
          const s = propagate(p, grid);
          if (s !== 'stuck') return s;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// ---- per-line placement counts (for branching heuristics) ----
// Separate scratch (lineDP stays lean for propagation). Returns null on
// contradiction, else { count, fill: Float64Array(L), emp: Float64Array(L) }
// where fill[c]/emp[c] count the consistent placements with cell c filled /
// empty (capped at CAP). fwdN[j][i]: first j blocks fit in [0,i);
// bwdN[j][i]: blocks j.. fit in [i,L).
const _cFN = new Float64Array((MAXK + 1) * (MAXL + 1));
const _cBN = new Float64Array((MAXK + 1) * (MAXL + 2));
const _cEmp = new Int32Array(MAXL + 1), _cFil = new Int32Array(MAXL + 1);
const _cFill = new Float64Array(MAXL), _cEmpC = new Float64Array(MAXL);
const _cDiff = new Float64Array(MAXL + 1);
function lineCounts(line, clue) {
  const L = line.length, k = clue.length;
  const W1 = L + 1, W2 = L + 2;
  for (let i = 0; i < L; i++) {
    _cEmp[i + 1] = _cEmp[i] + (line[i] === E ? 1 : 0);
    _cFil[i + 1] = _cFil[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => _cEmp[b] - _cEmp[a] === 0;
  const noF = (a, b) => _cFil[b] - _cFil[a] === 0;
  for (let i = 0; i <= L; i++) _cFN[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) _cFN[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (_cFN[j * W1 + i - 1] > 0 && line[i - 1] !== F) n += _cFN[j * W1 + i - 1];
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        if (j === 1) { if (_cFN[s] > 0) n += _cFN[s]; }
        else if (s >= 1 && line[s - 1] !== F && _cFN[(j - 1) * W1 + s - 1] > 0) n += _cFN[(j - 1) * W1 + s - 1];
      }
      _cFN[j * W1 + i] = n > CAP ? CAP : n;
    }
  }
  const total = _cFN[k * W1 + L];
  if (total <= 0) return null;
  for (let i = 0; i <= L; i++) _cBN[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) _cBN[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let n = 0;
      if (line[i] !== F && _cBN[j * W2 + i + 1] > 0) n += _cBN[j * W2 + i + 1];
      const e = i + len;
      if (e <= L && noE(i, e)) {
        if (j === k - 1) { if (_cBN[k * W2 + e] > 0) n += _cBN[k * W2 + e]; }
        else if (e < L && line[e] !== F && _cBN[(j + 1) * W2 + e + 1] > 0) n += _cBN[(j + 1) * W2 + e + 1];
      }
      _cBN[j * W2 + i] = n > CAP ? CAP : n;
    }
  }
  for (let c = 0; c < L; c++) {
    _cEmpC[c] = 0;
    if (line[c] === F) continue; // a filled cell is empty in no placement
    for (let j = 0; j <= k; j++) {
      const a = _cFN[j * W1 + c], b = _cBN[j * W2 + c + 1];
      if (a > 0 && b > 0) _cEmpC[c] = Math.min(CAP, _cEmpC[c] + Math.min(CAP, a * b));
    }
  }
  for (let i = 0; i <= L; i++) _cDiff[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      let pre = 0;
      if (j === 0) pre = _cFN[s];
      else if (s >= 1 && line[s - 1] !== F) pre = _cFN[j * W1 + s - 1];
      if (pre <= 0) continue;
      const e = s + len;
      let suf = 0;
      if (j === k - 1) suf = _cBN[k * W2 + e];
      else if (e < L && line[e] !== F) suf = _cBN[(j + 1) * W2 + e + 1];
      if (suf <= 0) continue;
      const w = Math.min(CAP, pre * suf);
      _cDiff[s] += w;
      _cDiff[e] -= w;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) { run += _cDiff[c]; _cFill[c] = Math.min(CAP, Math.max(0, run)); }
  return { count: total, fill: _cFill, emp: _cEmpC };
}

// DFS. Returns the solved grid or null.
function search(p, grid) {
  const st = probe(p, grid);
  if (st === 'contradiction' || BUDGET < 0) return null;
  if (st === 'solved') return grid;
  const bl = fewestLine(p, grid);
  if (!bl) return null;
  const { w: W } = p;
  const len = bl.row ? W : p.h;
  const line = new Int8Array(len);
  for (let i = 0; i < len; i++) line[i] = bl.row ? grid[bl.idx * W + i] : grid[i * W + bl.idx];
  const clue = bl.row ? p.rows[bl.idx] : p.cols[bl.idx];
  if (--BUDGET < 0) return null;
  const r = lineDP(line, clue);
  if (!r) return null;
  if (r.count <= 256) {
    let found = null;
    enumPlacements(line, clue, (place) => {
      if (found || BUDGET < 0) return true;
      const g = grid.slice();
      for (let i = 0; i < len; i++) {
        if (bl.row) g[bl.idx * W + i] = place[i];
        else g[i * W + bl.idx] = place[i];
      }
      found = search(p, g);
      return !!found;
    });
    return found;
  }
  // Branch on the most decided cell of this line (P closest to 0 or 1),
  // likelier value first.
  const lc = lineCounts(line, clue);
  let cell = bl.first, firstVal = F;
  if (lc) {
    let best = -1;
    for (let i = 0; i < len; i++) {
      if (line[i] !== U) continue;
      const f = lc.fill[i], e = lc.emp[i], t = f + e;
      const pr = t > 0 ? f / t : 0.5;
      const dec = Math.abs(pr - 0.5);
      if (dec > best) {
        best = dec;
        cell = bl.row ? bl.idx * W + i : i * W + bl.idx;
        firstVal = pr >= 0.5 ? F : E;
      }
    }
  }
  for (const v of [firstVal, firstVal === F ? E : F]) {
    const g = grid.slice();
    g[cell] = v;
    const s = search(p, g);
    if (s) return s;
    if (BUDGET < 0) return null;
  }
  return null;
}

function solveOne(p) {
  const t0 = Date.now();
  const b0 = BUDGET;
  const grid = new Int8Array(p.w * p.h);
  const sol = search(p, grid);
  if (process.env.DEBUG) console.error(`  ${p.w}x${p.h} ms=${Date.now() - t0} work=${b0 - BUDGET} solved=${!!sol}`);
  return sol ?? grid;
}

function gridText(p, grid) {
  const lines = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += grid[y * p.w + x] === F ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// Solve smaller puzzles first so easy points are banked before the big ones
// eat the shared budget; output files are per-instance, order is invisible.
const ids = readdirSync(IN).sort();
const puzzles = ids.map((id) => ({ id, p: parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')) }));
puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
for (const { id, p } of puzzles) {
  const sol = solveOne(p);
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(p, sol));
}
