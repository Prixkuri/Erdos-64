// Direct finite verification for treewidth 3, minimum degree 3 and lengths 4, 8, 16.
// Use --fixed-apex for G-x of treewidth at most 2 and lengths 4, 8.
// Run: node verify-treewidth-direct.mjs. Uses only the Node.js standard library.
import assert from 'node:assert/strict';

const fixedApex = process.argv.includes('--fixed-apex');
const forbidden = new Set(fixedApex ? [4, 8] : [4, 8, 16]);
const largest = Math.max(...forbidden);
const labels = n => Array.from({length: n}, (_, i) => i);
const isolated = n => Array.from({length: n}, () => []);

function permutations(xs) {
  if (!xs.length) return [[]];
  return xs.flatMap(x => permutations(xs.filter(y => y !== x)).map(p => [x, ...p]));
}

function boundaryOrders(size) {
  return permutations(labels(size)).filter(p => !fixedApex || p[0] === 0);
}
const orders = {3: boundaryOrders(3), 4: boundaryOrders(4)};

function addEdge(adj, x, y) {
  adj[x].push(y);
  adj[y].push(x);
}

function hasForbiddenCycle(adj) {
  const used = new Uint8Array(adj.length);
  for (let start = 0; start < adj.length; start++) {
    used[start] = 1;
    function extend(v, count, first) {
      if (forbidden.has(count) && first < v && adj[v].includes(start)) return true;
      if (count === largest) return false;
      for (const w of adj[v]) {
        if (w <= start || used[w]) continue;
        used[w] = 1;
        if (extend(w, count + 1, count === 1 ? w : first)) return true;
        used[w] = 0;
      }
      return false;
    }
    if (extend(start, 1, -1)) return true;
    used[start] = 0;
  }
  return false;
}

// Mark the bag as a set, or prescribe its exact vertex correspondence for the automorphism count.
function sameTopology(left, right, bagSize, boundaryMap) {
  if (left.length !== right.length) return false;
  const n = left.length, image = Array(n).fill(-1), used = Array(n).fill(false);
  const possible = left.map((row, i) => labels(n).filter(j =>
    (i < bagSize) === (j < bagSize) && (!fixedApex || (i === 0) === (j === 0)) &&
    row.length === right[j].length &&
    (!boundaryMap || i >= bagSize || boundaryMap[i] === j)));
  function extend() {
    let chosen = -1, best;
    for (let v = 0; v < n; v++) {
      if (image[v] >= 0) continue;
      const options = possible[v].filter(w => !used[w] &&
        image.every((y, x) => y < 0 || left[v].includes(x) === right[w].includes(y)));
      if (options.length === 0) return false;
      if (best === undefined || options.length < best.length) {
        chosen = v;
        best = options;
      }
    }
    if (chosen < 0) return true;
    for (const w of best) {
      image[chosen] = w;
      used[w] = true;
      if (extend()) return true;
      used[w] = false;
      image[chosen] = -1;
    }
    return false;
  }
  return extend();
}

const states = [], known = {3: new Map(), 4: new Map()}, processed = {3: [], 4: []};
const productions = new Map();
let tested = 0, largestTestGraph = 0;

function submit(b, adj, parents, privateIncrease) {
  tested++;
  largestTestGraph = Math.max(largestTestGraph, adj.length);
  if (hasForbiddenCycle(adj)) return;
  const key = [adj.slice(0, b), adj.slice(b)]
    .map(rows => rows.map(row => row.length).sort((a, b) => a - b).join(',')).join('/');
  if (!known[b].has(key)) known[b].set(key, []);
  const bucket = known[b].get(key);
  let id = bucket.find(i => sameTopology(adj, states[i].adj, b));
  if (id === undefined) {
    id = states.length;
    bucket.push(id);
    states.push({id, b, adj});
  }
  const rule = {id, parents, privateIncrease};
  productions.set([id, ...parents, privateIncrease].join(','), rule);
}

function glue(four, three) {
  for (const p of orders[4]) {
    const offset = four.adj.length - 3;
    const adj = four.adj.map(row => [...row]).concat(isolated(three.adj.length - 3));
    const image = i => i < 3 ? p[i] : i + offset;
    for (let v = 0; v < three.adj.length; v++) {
      for (const w of three.adj[v]) if (v < w) addEdge(adj, image(v), image(w));
    }
    submit(4, adj, [four.id, three.id], 0);
  }
}

submit(3, isolated(3), [], 0);
for (const state of states) {
  const {adj, b, id} = state;
  processed[b].push(state);
  if (b === 3) {
    const pairs = [[0, 1], [0, 2], [1, 2]];
    for (let mask = 0; mask < 8; mask++) {
      const finished = adj.map(row => [...row]);
      pairs.forEach(([v, w], i) => { if (mask & (1 << i)) addEdge(finished, v, w); });
      if (finished.slice(0, 3).every(row => row.length >= 3) && !hasForbiddenCycle(finished)) {
        throw new Error('Accepted graph: ' + JSON.stringify(finished));
      }
    }
    const fresh = adj.map(row => row.map(j => j < 3 ? j : j + 1));
    fresh.splice(3, 0, []);
    submit(4, fresh, [id], 0);
    for (const four of processed[4]) glue(four, state);
  } else {
    for (const three of processed[3]) glue(state, three);
    for (let forgotten = fixedApex ? 1 : 0; forgotten < 4; forgotten++) {
      const p = labels(adj.length);
      [p[3], p[forgotten]] = [p[forgotten], p[3]];
      const rotated = p.map(v => adj[v].map(w => p[w]));
      for (let mask = 0; mask < 8; mask++) {
        const next = rotated.map(row => [...row]);
        for (let j = 0; j < 3; j++) if (mask & (1 << j)) addEdge(next, j, 3);
        if (next[3].length >= 3) submit(3, next, [id], 1);
      }
    }
  }
}

// A bound for every production certifies the bound for every finite derivation.
const bound = states.map(() => -Infinity);
const value = rule => rule.parents.reduce((n, i) => n + bound[i], rule.privateIncrease);
for (let pass = 0; pass <= states.length; pass++) {
  let changed = false;
  for (const rule of productions.values()) {
    const candidate = value(rule);
    if (candidate > bound[rule.id]) {
      bound[rule.id] = candidate;
      changed = true;
    }
  }
  if (!changed) break;
}
assert(bound.every(Number.isFinite));
for (const rule of productions.values()) assert(value(rule) <= bound[rule.id]);
const byBoundary = {};
for (const {b, adj, id} of states) {
  const incident = adj.slice(0, b).filter(row => row.length).length;
  const key = b + '/' + incident;
  byBoundary[key] = Math.max(byBoundary[key] ?? 0, bound[id]);
}
// Count labelings again from actual boundary permutations induced by automorphisms.
const labeled = {3: 0, 4: 0};
for (const {b, adj} of states) {
  const symmetries = orders[b].filter(p => sameTopology(adj, adj, b, p)).length;
  labeled[b] += orders[b].length / symmetries;
}
if (fixedApex) {
  assert.deepEqual([states.length, labeled[3], labeled[4]], [28, 14, 76]);
  assert.equal(Math.max(...bound), 6);
  console.log({representatives: states.length, labeled, tested, largestTestGraph,
    productions: productions.size, maximumPrivate: Math.max(...bound)});
} else {
  assert.deepEqual([states.length, labeled[3], labeled[4]], [48, 62, 413]);
  assert.deepEqual(byBoundary, {'3/0': 0, '3/3': 15, '4/0': 0, '4/3': 15, '4/4': 13});
  for (const {b, adj} of states) assert(adj.slice(b).every(row => row.length === 3));
  const threeLeaves = states.filter(({b, adj}) => b === 3 && adj.slice(0, b).every(row => row.length === 1));
  const threeLeafSizes = threeLeaves.map(({adj, b}) => adj.length - b).sort((x, y) => x - y);
  assert.deepEqual(threeLeafSizes, [1, 3, 7, 7, 15]);
  console.log({representatives: states.length, labeled: [labeled[3], labeled[4]],
    tested, largestTestGraph, productions: productions.size, maximumPrivateByBagAndIncident: byBoundary,
    privateSizesWithThreeLeaves: threeLeafSizes});
}
