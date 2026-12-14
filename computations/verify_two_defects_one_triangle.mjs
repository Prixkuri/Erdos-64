// Grow a graph from a prescribed short cycle. Bit masks use at most 21 vertices.
const limit = Number(process.argv[2] ?? 21);
const anyTriangles = process.argv.includes("--any-triangles");
const triangleFree = process.argv.includes("--triangle-free");
const triangleBudget = triangleFree ? 0 : anyTriangles ? Infinity : process.argv.includes("--two-triangles") ? 2 : 1;
if (!Number.isInteger(limit) || limit < 3 || limit > 21) {
  throw new Error("The order bound must be an integer from 3 to 21");
}
const adjacency = new Int32Array(limit);
const degree = new Int8Array(limit);
const visits = Array(limit + 1).fill(0);

function toggle(u, v, delta) {
  adjacency[u] ^= 1 << v;
  adjacency[v] ^= 1 << u;
  degree[u] += delta;
  degree[v] += delta;
}

function allowedEndpoints(u, order, candidates, triangles) {
  let allowed = candidates & ~(adjacency[u] | (1 << u));
  // A new edge closing a path of length 3, 7, or 15 gives a forbidden cycle.
  // Once the triangle budget is exhausted, also exclude length 2.
  const last = order > 15 ? 15 : order > 7 ? 7 : 3;
  function walk(vertex, used, length) {
    if ((triangles >= triangleBudget && length === 2) || length === 3 || length === 7 || length === 15) {
      allowed &= ~(1 << vertex);
    }
    if (length === last || !allowed) return;
    let next = adjacency[vertex] & ~used;
    while (next && allowed) {
      const bit = next & -next;
      next ^= bit;
      walk(31 - Math.clz32(bit), used | bit, length + 1);
    }
  }
  walk(u, 1 << u, 0);
  return allowed;
}

function search(order, start, marked, triangles, lower = 0) {
  visits[order]++;
  let u = start;
  while (u < order && (degree[u] >= 3 || (marked & (1 << u)))) u++;
  if (u === order) {
    throw new Error("Surviving graph, adjacency masks " + Array.from(adjacency.slice(0, order)));
  }
  if (u !== start) lower = 0;
  // Mark only vertices that are already of degree 2; they receive no further edges.
  if (degree[u] === 2 && (marked & (marked - 1)) === 0) {
    search(order, u + 1, marked | (1 << u), triangles);
  }
  const candidates = ((1 << order) - 1) & ~((1 << lower) - 1) & ~marked;
  let options = allowedEndpoints(u, order, candidates, triangles);
  while (options) {
    const bit = options & -options;
    options ^= bit;
    const v = 31 - Math.clz32(bit);
    // Two common neighbors would already give a 4-cycle.
    const nextTriangles = triangles + Number(Boolean(adjacency[u] & adjacency[v]));
    toggle(u, v, 1);
    search(order, u, marked, nextTriangles, v + 1);
    toggle(u, v, -1);
  }
  if (order < limit) {
    toggle(u, order, 1);
    search(order + 1, u, marked, triangles, order + 1);
    toggle(u, order, -1);
  }
}

for (const seed of triangleFree ? [5, 6, 7] : [3]) {
  if (seed > limit) continue;
  for (let i = 0; i < seed; i++) toggle(i, (i + 1) % seed, 1);
  search(seed, 0, 0, Number(seed === 3));
  for (let i = 0; i < seed; i++) toggle(i, (i + 1) % seed, -1);
  console.log(JSON.stringify({limit, seed, triangleBudget: String(triangleBudget), visits,
    total: visits.reduce((sum, value) => sum + value), survivors: 0}));
  visits.fill(0);
}
