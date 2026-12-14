// One central 19-vertex path and six disjoint copies. At each column the
// central vertex chooses one of the six copies for its matching edge.
const columns = 19;
const tracks = 6;
const order = (tracks + 1) * columns;
const adjacent = Array.from({length: order}, (_, vertex) => {
  const neighbors = [];
  if (vertex % columns > 0) neighbors.push(vertex - 1);
  if (vertex % columns < columns - 1) neighbors.push(vertex + 1);
  return neighbors;
});
const visiting = new Uint8Array(order);
let states = 0, deepest = 0;

function forbidden(source, target) {
  function path(vertex, length) {
    if (vertex === target) return [3, 7, 15, 31].includes(length);
    if (length === 31) return false;
    const gap = Math.abs(vertex % columns - target % columns);
    if (gap > 31 - length) return false;
    visiting[vertex] = 1;
    const found = adjacent[vertex].some(next => !visiting[next] && path(next, length + 1));
    visiting[vertex] = 0;
    return found;
  }
  return path(source, 0);
}

function extend(column, usedTracks) {
  states++;
  deepest = Math.max(deepest, column);
  if (column === columns) return true;
  // A permutation of as-yet unused target paths does not change the graph.
  for (let track = 1; track <= Math.min(usedTracks + 1, tracks); track++) {
    const target = column + track * columns;
    if (forbidden(column, target)) continue;
    adjacent[column].push(target);
    adjacent[target].push(column);
    if (extend(column + 1, Math.max(usedTracks, track))) return true;
    adjacent[target].pop();
    adjacent[column].pop();
  }
  return false;
}

const survives = extend(0, 0);
console.log(JSON.stringify({columns, tracks, states, deepest, survives}));
if (survives) process.exitCode = 1;
