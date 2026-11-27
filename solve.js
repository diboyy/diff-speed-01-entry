// solve.js — a fast drop-in for makefun-diff 1.0.0.
//
// Written from the competition spec (RULES.txt) only: exact Myers line diff
// with makefun-diff's patch format. No dependency, no I/O, stdlib only.
//
// Algorithm
// --------
// 1. Split each text into lines (cut after every '\n'; a last line with no
//    '\n' is a line too) and map each distinct line string to a small integer
//    id, so the hot loop compares ints instead of strings. A line string
//    keeps its trailing '\n' when it has one, so two lines are equal exactly
//    when their strings are equal, newline-or-its-absence included.
// 2. Trim the common prefix of lines, then the common suffix of what is left.
// 3. On the middle, Myers's greedy search: on each diagonal keep the path
//    reaching furthest into the old text; when a deletion and an insertion
//    reach the same point the deletion wins; never step past either text's
//    end; follow every run of equal lines as far as it goes; the first path
//    to reach both ends is the script. Diagonals live in Int32Arrays; the
//    per-depth diagonal arrays are kept in one flat trace for the backtrack.
// 4. Format the patch: header, then hunks of up to 3 kept lines around each
//    run of changes (runs at most 6 kept lines apart share a hunk), each run
//    listing its deletions before its insertions. A line that ends its text
//    with no newline is written with one and followed by a '%' line.

const KEEP = 0;
const DEL = 1;
const INS = 2;

// Scratch buffers, reused across cases (buffers only — no result is cached
// from one case to the next; every case is tokenised and diffed from scratch).
let _vp = new Int32Array(0);
let _vc = new Int32Array(0);
let _vCap = 0;
let _tr = new Int32Array(1 << 20);
let _trCap = 1 << 20;

function splitLines(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const idx = text.indexOf('\n', start);
    if (idx < 0) break;
    lines.push(text.slice(start, idx + 1));
    start = idx + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

function tokenise(lines, map, out) {
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
    }
    out[i] = id;
  }
}

// Myers on the middles am[0..N), bm[0..M); returns the edit ops forward:
// KEEP / DEL / INS, one per line step.
function myersOps(am, bm, N, M) {
  const maxD = N + M;
  const width = 2 * maxD + 1;
  if (_vCap < width) {
    _vCap = width;
    _vp = new Int32Array(width);
    _vc = new Int32Array(width);
  }
  const off = maxD;
  let vp = _vp;
  let vc = _vc;

  // Depth 0: the opening snake. (After prefix trim the middle's first
  // lines differ, so this snake is length 0 and x is 0 — but write it into
  // vp, the buffer depth 1 reads as its previous row, not vc.)
  let x = 0;
  let y = 0;
  while (x < N && y < M && am[x] === bm[y]) {
    x++;
    y++;
  }
  vp[off] = x;
  let D = -1;
  if (x >= N && y >= M) {
    D = 0;
  } else {
    _tr[0] = x; // trace row 0: base 0, one entry.
    let found = false;
    const KM = N - M; // only diagonal N-M can reach (N, M)
    for (let d = 1; d <= maxD && !found; d++) {
      // vp holds row d-1, vc is written for row d.
      // Edge k = -d: insertion only (the deletion candidate is off the row).
      {
        const k = -d;
        let xx = vp[off + k + 1];
        let yy = xx - k;
        while (xx < N && yy < M && am[xx] === bm[yy]) {
          xx++;
          yy++;
        }
        vc[off + k] = xx;
        if (k === KM && xx >= N) {
          D = d;
          found = true;
        }
      }
      if (!found) {
        // Interior diagonals: both candidates are on the previous row.
        for (let k = -d + 2; k <= d - 2; k += 2) {
          const a = vp[off + k - 1];
          const b = vp[off + k + 1];
          let xx;
          // Deletion wins the tie: insertion only when it reaches strictly
          // further (b > a + 1); on a + 1 == b the deletion's path is kept.
          if (a + 1 < b) xx = b;
          else xx = a + 1;
          let yy = xx - k;
          while (xx < N && yy < M && am[xx] === bm[yy]) {
            xx++;
            yy++;
          }
          vc[off + k] = xx;
          if (k === KM && xx >= N) {
            D = d;
            found = true;
            break;
          }
        }
      }
      if (!found) {
        // Edge k = d: deletion only (the insertion candidate is off the row).
        const k = d;
        let xx = vp[off + k - 1] + 1;
        let yy = xx - k;
        while (xx < N && yy < M && am[xx] === bm[yy]) {
          xx++;
          yy++;
        }
        vc[off + k] = xx;
        if (k === KM && xx >= N) {
          D = d;
          found = true;
        }
      }
      if (!found) {
        // Store row d into the flat trace: base d*d, entries k+d.
        const base = d * d;
        const need = base + 2 * d + 1;
        if (need > _trCap) {
          let nc = _trCap;
          while (nc < need) nc *= 2;
          const nt = new Int32Array(nc);
          nt.set(_tr.subarray(0, base));
          _tr = nt;
          _trCap = nc;
        }
        _tr.set(vc.subarray(off - d, off + d + 1), base);
        const tmp = vp;
        vp = vc;
        vc = tmp;
      }
    }
  }

  // Backtrack from (N, M) through the trace.
  const opsRev = [];
  let bx = N;
  let by = M;
  for (let d = D; d > 0; d--) {
    const k = bx - by;
    const base = (d - 1) * (d - 1);
    const od = d - 1;
    const a = k - 1 < -od ? -1 : _tr[base + (k - 1 + od)];
    const b = k + 1 > od ? -1 : _tr[base + (k + 1 + od)];
    let prevK;
    if (k === -d || (k !== d && a + 1 < b)) prevK = k + 1;
    else prevK = k - 1;
    const prevX = _tr[base + (prevK + od)];
    const prevY = prevX - prevK;
    while (bx > prevX && by > prevY) {
      opsRev.push(KEEP);
      bx--;
      by--;
    }
    if (bx === prevX) {
      opsRev.push(INS);
      by--;
    } else {
      opsRev.push(DEL);
      bx--;
    }
  }
  while (bx > 0 && by > 0) {
    opsRev.push(KEEP);
    bx--;
    by--;
  }
  while (bx > 0) {
    opsRev.push(DEL);
    bx--;
  }
  while (by > 0) {
    opsRev.push(INS);
    by--;
  }
  opsRev.reverse();
  return opsRev;
}

function emitLine(out, prefix, line) {
  if (line.charCodeAt(line.length - 1) === 10) out.push(prefix, line);
  else out.push(prefix, line, '\n%\n');
}

export function run(input) {
  const oldText = input.old;
  const newText = input.new;
  const oldLines = splitLines(oldText);
  const newLines = splitLines(newText);
  const N = oldLines.length;
  const M = newLines.length;

  const map = new Map();
  const a = new Int32Array(N);
  const b = new Int32Array(M);
  tokenise(oldLines, map, a);
  tokenise(newLines, map, b);

  // Common prefix, then common suffix of what is left.
  let lo = 0;
  while (lo < N && lo < M && a[lo] === b[lo]) lo++;
  let hiOld = N;
  let hiNew = M;
  while (hiOld > lo && hiNew > lo && a[hiOld - 1] === b[hiNew - 1]) {
    hiOld--;
    hiNew--;
  }
  const n2 = hiOld - lo;
  const m2 = hiNew - lo;

  let midOps;
  if (n2 === 0) {
    midOps = new Array(m2).fill(INS);
  } else if (m2 === 0) {
    midOps = new Array(n2).fill(DEL);
  } else {
    midOps = myersOps(a.subarray(lo, hiOld), b.subarray(lo, hiNew), n2, m2);
  }

  // Collect the runs of changes (maximal del/ins stretches) with their
  // positions, so hunks can be built from them.
  const runs = [];
  let oi = lo;
  let ni = lo;
  let cur = null;
  const endRun = () => {
    if (cur) {
      runs.push(cur);
      cur = null;
    }
  };
  for (let i = 0; i < midOps.length; i++) {
    const op = midOps[i];
    if (op === KEEP) {
      endRun();
      oi++;
      ni++;
    } else if (op === DEL) {
      if (!cur) cur = { oi0: oi, ni0: ni, dels: [], inss: [] };
      cur.dels.push(oi);
      oi++;
    } else {
      if (!cur) cur = { oi0: oi, ni0: ni, dels: [], inss: [] };
      cur.inss.push(ni);
      ni++;
    }
  }
  endRun();

  // Group runs into hunks: runs at most 6 kept lines apart share a hunk.
  const hunks = [];
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    deleted += r.dels.length;
    inserted += r.inss.length;
  }
  for (let i = 0; i < runs.length; ) {
    let j = i;
    let lastEndOi = runs[i].oi0 + runs[i].dels.length;
    while (j + 1 < runs.length) {
      const gap = runs[j + 1].oi0 - lastEndOi;
      if (gap > 6) break;
      j++;
      lastEndOi = runs[j].oi0 + runs[j].dels.length;
    }
    hunks.push([i, j]);
    i = j + 1;
  }

  const out = [];
  out.push(
    `makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`,
  );
  let prevEndOi = 0;
  for (const [i, j] of hunks) {
    const first = runs[i];
    const last = runs[j];
    const lastEndOi = last.oi0 + last.dels.length;
    const lastEndNi = last.ni0 + last.inss.length;
    const ctxBefore = Math.min(3, first.oi0 - prevEndOi);
    const ctxAfter = Math.min(3, N - lastEndOi);
    const oiH = first.oi0 - ctxBefore;
    const niH = first.ni0 - ctxBefore;
    const ol = lastEndOi + ctxAfter - oiH;
    const nl = lastEndNi + ctxAfter - niH;
    out.push(`@ ${oiH + 1} ${ol} ${niH + 1} ${nl}\n`);
    for (let t = 0; t < ctxBefore; t++) emitLine(out, '=', oldLines[oiH + t]);
    for (let r = i; r <= j; r++) {
      if (r > i) {
        const prev = runs[r - 1];
        const gapStart = prev.oi0 + prev.dels.length;
        for (let t = gapStart; t < runs[r].oi0; t++) emitLine(out, '=', oldLines[t]);
      }
      for (const d of runs[r].dels) emitLine(out, '-', oldLines[d]);
      for (const s of runs[r].inss) emitLine(out, '+', newLines[s]);
    }
    for (let t = 0; t < ctxAfter; t++) emitLine(out, '=', oldLines[lastEndOi + t]);
    prevEndOi = lastEndOi;
  }
  return out.join('');
}
