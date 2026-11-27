// solve.js — a faster drop-in for makefun-diff 1.0.0.
//
// It returns exactly makefun-diff's answer for every input: the same lines,
// the same Myers search (common prefix, then common suffix, then the greedy
// search that keeps, on each diagonal, the path furthest into the old text
// and takes the deletion when a deletion and an insertion reach one point),
// and the same patch. It is faster because the search compares interned
// line ids through typed arrays and builds no object per step: the reference
// allocates a path object for every step of every diagonal, and its history
// is a linked list it walks to read the runs back.

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const CONTEXT = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text, ids, strs, intern) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) {
    const line = parts[i] + '\n';
    ids.push(intern(line));
    strs.push(line);
  }
  if (parts[last] !== '') {
    ids.push(intern(parts[last]));
    strs.push(parts[last]);
  }
}

/**
 * The edit ops of the middle region, in forward order. Each op is the point
 * before the edit, { del, ox, ny }: a deletion removes old line ox (the new
 * position stays ny), an insertion adds new line ny (the old position stays
 * ox). The keeps before an op run from the previous op's end to (ox, ny).
 */
function myersOps(a, b) {
  const n = a.length;
  const m = b.length;
  const max = n + m;
  // allV[d]: the furthest old-lines-consumed count on each diagonal at
  // depth d, indexed by k + d. Kept whole so the walk back can recompute
  // each step's predecessor exactly as the forward search chose it.
  const allV = [];
  let vPrev = new Int32Array(1);
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) { x++; y++; }
  vPrev[0] = x;
  allV.push(vPrev);
  let d = 0;
  if (x < n || y < m) {
    let vCur;
    for (d = 1; d <= max; d++) {
      vCur = new Int32Array(2 * d + 1);
      let done = false;
      for (let k = -d; k <= d; k += 2) {
        // The (d-1)-points on the neighbouring diagonals; a diagonal out of
        // range at depth d-1 holds no path, as in the reference.
        const del = k - 1 >= -(d - 1) ? vPrev[k - 1 + (d - 1)] : -1;
        const ins = k + 1 <= d - 1 ? vPrev[k + 1 + (d - 1)] : -1;
        // A deletion consumes old line del, an insertion new line ins - k;
        // neither may move past its text's end.
        const canDel = del >= 0 && del < n;
        const canIns = ins >= 0 && ins - k <= m;
        if (!canDel && !canIns) {
          vCur[k + d] = -1;
          continue;
        }
        // The candidate further into the old text; the deletion on a tie:
        // byDel is del (removePath.oldPos + 1), byIns is ins - 1
        // (addPath.oldPos), so the deletion wins when del >= ins - 1.
        let nx;
        if (canDel && (!canIns || del >= ins - 1)) nx = del + 1;
        else nx = ins;
        let ny = nx - k;
        while (nx < n && ny < m && a[nx] === b[ny]) { nx++; ny++; }
        vCur[k + d] = nx;
        if (nx >= n && ny >= m) { done = true; break; }
      }
      allV.push(vCur);
      vPrev = vCur;
      if (done) break;
    }
  }
  // Walk back from (n, m), one op per depth, recomputing each step's
  // predecessor from the stored V arrays with the same guards and tie-break.
  const ops = [];
  x = n;
  y = m;
  for (let dd = d; dd >= 1; dd--) {
    const k = x - y;
    const prev = allV[dd - 1];
    const del = k - 1 >= -(dd - 1) ? prev[k - 1 + (dd - 1)] : -1;
    const ins = k + 1 <= dd - 1 ? prev[k + 1 + (dd - 1)] : -1;
    const canDel = del >= 0 && del < n;
    const canIns = ins >= 0 && ins - k <= m;
    if (canDel && (!canIns || del >= ins - 1)) {
      // Deletion: the path stood at (del, del - (k - 1)) and old line del goes.
      ops.push({ del: true, ox: del, ny: del - (k - 1) });
      x = del;
      y = del - (k - 1);
    } else {
      // Insertion: the path stood at (ins, ins - (k + 1)) and new line ins - (k + 1) goes.
      ops.push({ del: false, ox: ins, ny: ins - (k + 1) });
      x = ins;
      y = ins - (k + 1);
    }
  }
  return ops.reverse();
}

/** The middle region's runs, in order, from its edit ops. */
function middleRuns(a, b, ops) {
  const n = a.length;
  const runs = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  let cx = 0;
  let cy = 0;
  for (const op of ops) {
    push(KEEP, op.ox - cx);
    if (op.del) {
      push(DELETE, 1);
      cx = op.ox + 1;
      cy = op.ny;
    } else {
      push(INSERT, 1);
      cx = op.ox;
      cy = op.ny + 1;
    }
  }
  push(KEEP, n - cx);
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  // One intern table for both texts, so the search compares integer ids.
  const intern = new Map();
  const internLine = (line) => {
    let id = intern.get(line);
    if (id === undefined) { id = intern.size; intern.set(line, id); }
    return id;
  };
  const aIds = [];
  const aStrs = [];
  const bIds = [];
  const bStrs = [];
  tokenize(input.old, aIds, aStrs, internLine);
  tokenize(input.new, bIds, bStrs, internLine);
  const n = aIds.length;
  const m = bIds.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const midA = aIds.slice(prefix, n - suffix);
  const midB = bIds.slice(prefix, m - suffix);
  const ops = myersOps(midA, midB);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...middleRuns(midA, midB, ops));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, aStrs[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, aStrs[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, bStrs[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, aStrs[at]));
  }
  return out.join('');
}
