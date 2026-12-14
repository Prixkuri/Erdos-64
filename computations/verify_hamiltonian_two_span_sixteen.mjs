// Thirteen paths indexed by (i,j) with |i|+|j| <= 2. A vertex of an
// inner path is matched to the same column of an adjacent path.
const columns = 8;
const coordinates = new Map();
const paths = [];
const centralOrder = [];
const options = [];
for (let i = -2; i <= 2; i++) {
  for (let j = -2; j <= 2; j++) {
    if (Math.abs(i) + Math.abs(j) > 2) continue;
    const row = [];
    coordinates.set([i, j].join(','), row);
    for (let x = 0; x < columns; x++) {
      const u = paths.length;
      row.push(u);
      paths.push([]);
      if (x > 0) {
        paths[u].push(u-1);
        paths[u-1].push(u);
      }
    }
  }
}
const steps = [[0, 1], [0, -1], [1, 0], [-1, 0]];
for (let x = 0; x < columns; x++) {
  for (const [i, j] of [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
    const u = coordinates.get([i, j].join(','))[x];
    centralOrder.push(u);
    options[u] = steps.map(([dy, dz]) =>
      coordinates.get([i + dy, j + dz].join(','))[x]);
  }
}

const partner = new Int16Array(paths.length).fill(-1);
const visited = new Uint8Array(paths.length);
const distance = new Int16Array(paths.length);
const queue = new Int16Array(paths.length);
function closesForbiddenCycle(start, end) {
  distance.fill(99);
  distance[end] = 0;
  queue[0] = end;
  let head = 0, tail = 1;
  while (head < tail) {
    const u = queue[head++];
    const d = distance[u] + 1;
    if (d > 15) continue;
    for (const v of paths[u]) {
      if (distance[v] > d) { distance[v] = d; queue[tail++] = v; }
    }
    const v = partner[u];
    if (v >= 0 && distance[v] > d) { distance[v] = d; queue[tail++] = v; }
  }
  function walk(u, length) {
    if (u === end) return length === 3 || length === 7 || length === 15;
    if (distance[u] + length > 15) return false;
    visited[u] = 1;
    let found = paths[u].some(v => !visited[v] && walk(v, length + 1));
    const v = partner[u];
    if (!found && v >= 0 && !visited[v]) found = walk(v, length + 1);
    visited[u] = 0;
    return found;
  }
  return walk(start, 0);
}

let states = 0;
function complete() {
  states++;
  const u = centralOrder.find(vertex => partner[vertex] < 0);
  if (u === undefined) return true;
  // The lattice symmetries permute the four potential first edges.
  const candidates = u === centralOrder[0] ? options[u].slice(0, 1) : options[u];
  for (const v of candidates) {
    if (partner[v] >= 0 || closesForbiddenCycle(u, v)) continue;
    partner[u] = v;
    partner[v] = u;
    if (complete()) return true;
    partner[u] = partner[v] = -1;
  }
  return false;
}
const survives = complete();
console.log(JSON.stringify({columns, states, survives}));
if (survives) process.exitCode = 1;
