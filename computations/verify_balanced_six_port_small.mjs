// Enumerate connected bipartite shores with a prescribed degree sequence.
// In seven-independent mode the smaller colour has two ports, the larger
// has five, and no two ports are neighbours.
// In seven-one-high mode column zero has degree four. The eight ports
// are independent and the last argument counts those on the column side.
const size = Number(process.argv[2]);
const mode = process.argv[3] ?? "balanced";
const seven = mode === "seven-independent";
const high = mode === "seven-one-high";
const lowColumns = high ? Number(process.argv[4]) : seven ? 2 : 3;
if (!["balanced", "seven-independent", "seven-one-high"].includes(mode) ||
    !Number.isInteger(size) || size < 3 || size > (high ? 17 : 15) ||
    (seven && size < 4) || (high && ![0, 3, 6].includes(lowColumns))) {
  throw Error("usage: node verify_balanced_six_port_small.mjs SIZE [balanced|seven-independent|seven-one-high LOW_COLUMNS]");
}
const lowRows = high ? 8 - lowColumns : seven ? 5 : 3;
const rowCount = high ? size + 3 - 2 * lowColumns / 3 : size + Number(seven);
const neighbours = Array.from({length: rowCount + size}, () => []);
const capacity = v => high ? (v === 0 ? 4 : 3) : (v < lowColumns ? 2 : 3);
let nodes = 0, completions = 0;
let example;

// A new row through two columns closes a forbidden cycle exactly when
// those columns already have a simple path of length 2, 6, or 14.
function blockedPartners(start) {
  let blocked = 0;
  const seen = new Uint8Array(neighbours.length);
  function visit(v, length) {
    seen[v] = 1;
    if (length === 2 || length === 6 || length === 14) blocked |= 1 << v;
    if (length < 14) {
      for (const w of neighbours[v]) if (!seen[w]) visit(w, length + 1);
    }
    seen[v] = 0;
  }
  visit(start, 0);
  return blocked;
}

function search(column, known, rows, pairs, lastPartner, lowDone = 0) {
  nodes++;
  if (high && (lowDone > lowColumns || lowDone + size - column < lowColumns)) return;
  if (column === size) {
    if (rows !== rowCount || pairs !== lowRows) throw Error("wrong endpoint degrees");
    const reached = new Set([0]);
    for (const v of reached) for (const w of neighbours[v]) reached.add(w);
    if (reached.size === size + rowCount) {
      completions++;
      example ??= neighbours.slice(size).map(row => [...row]);
    }
    return;
  }
  if (column >= known) return;
  // In the one-high case only the four-valent root is labelled in advance.
  // Decide which other columns have degree two when their last row is known.
  if (high && column > 0 && lowDone < lowColumns && neighbours[column].length === 2 &&
      neighbours[column].every(w => neighbours[w].length === 3)) {
    search(column + 1, known, rows, pairs, column + 1, lowDone + 1);
  }
  if (neighbours[column].length === capacity(column)) {
    search(column + 1, known, rows, pairs, column + 1, lowDone);
    return;
  }
  if (rows === rowCount) return;
  const blocked = blockedPartners(column);
  const line = size + rows;
  function addRow(entries) {
    for (const v of entries) {
      neighbours[line].push(v);
      neighbours[v].push(line);
    }
    search(column, Math.max(known, entries.at(-1) + 1), rows + 1,
      pairs + Number(entries.length === 2), entries[1], lowDone);
    for (const v of entries) neighbours[v].pop();
    neighbours[line].length = 0;
  }
  for (let q = lastPartner + 1; q <= known && q < size; q++) {
    if (neighbours[q].length === capacity(q) || (blocked & (1 << q))) continue;
    if (pairs < lowRows && (!seven || column >= lowColumns)) addRow([column, q]);
    if (rows - pairs === rowCount - lowRows) continue;
    const forbidden = blocked | blockedPartners(q);
    for (let r = q + 1; r <= Math.max(known, q + 1) && r < size; r++) {
      if (neighbours[r].length === capacity(r) || (forbidden & (1 << r))) continue;
      addRow([column, q, r]);
    }
  }
}
search(0, high ? 1 : lowColumns, 0, 0, 0);
console.log(JSON.stringify({size, nodes, completions, example}));
