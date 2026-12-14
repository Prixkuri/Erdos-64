// List dihedral orbits of chord matchings on C_n that avoid smaller dyadic cycles.
const n = Number(process.argv[2] ?? 32);
if (![16, 32].includes(n)) throw new Error("Use n=16 or n=32");
const forbidden = new Set([4, 8, 16].filter(length => length < n));
const code = (a, b) => Math.min(a, b) * n + Math.max(a, b);
const ends = e => [Math.floor(e / n), e % n];
const candidates = [];
for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
  const d = b - a;
  if (d % 2 && d > 1 && d < n - 1 && !forbidden.has(d + 1) && !forbidden.has(n - d + 1)) {
    candidates.push(code(a, b));
  }
}
const transformations = [];
for (const direction of [1, -1]) for (let shift = 0; shift < n; shift++) {
  const table = [];
  for (const e of candidates) {
    const [a, b] = ends(e);
    table[e] = code((shift + direction*a + n)%n, (shift + direction*b + n)%n);
  }
  transformations.push(table);
}
function canonical(edges) {
  let best;
  for (const map of transformations) {
    const key = edges.map(e => map[e]).sort((a,b) => a-b).join(",");
    if (best === undefined || key < best) best = key;
  }
  return best;
}
function forbiddenPath(adj, a, b) {
  const maxLength = n/2 - 1;
  function dfs(v, length, visited) {
    if (v === b) return forbidden.has(length + 1);
    if (length === maxLength) return false;
    for (const w of adj[v]) {
      if (!(visited & (1 << w)) && dfs(w, length+1, visited | (1 << w))) return true;
    }
    return false;
  }
  return dfs(a, 0, 1 << a);
}
// Returns a Hall cut on the cycle for which the available crossing chords
// could outweigh the reverse cycle edges by at least three.
function possibleCut(edges) {
  const from = new Int8Array(n/2).fill(-1);
  for (const e of edges) {
    const [a,b] = ends(e);
    const left = a % 2 ? b : a;
    const right = a % 2 ? a : b;
    from[left/2] = right >> 1;
  }
  for (let mask=1; mask<(1 << (n/2))-1; mask++) {
    let backwards = 0, forwards = 0;
    const neighbors = mask | (mask >> 1) | ((mask & 1) << (n/2-1));
    for (let i = 0; i < n/2; i++) {
      if ((mask >> i) & 1) {
        if (from[i] >= 0 && !((neighbors >> from[i]) & 1)) forwards++;
      } else {
        if ((neighbors >> i) & 1) backwards++;
        if ((neighbors >> ((i+n/2-1)%(n/2))) & 1) backwards++;
      }
    }
    if (forwards >= backwards+3) return mask;
  }
  return 0;
}
let level = new Set([""]);
let k = 0;
while (level.size) {
  const next = new Set();
  let deficient = 0;
  for (const key of level) {
    const edges = key ? key.split(",").map(Number) : [];
    if (k>=5 && possibleCut(edges)) deficient++;
    const adj = Array.from({length:n}, (_,i) => [(i+n-1)%n, (i+1)%n]);
    for (const e of edges) {
      const [a,b] = ends(e);
      adj[a].push(b);
      adj[b].push(a);
    }
    for (const e of candidates) {
      const [a,b] = ends(e);
      if (adj[a].length===2 && adj[b].length===2 && !forbiddenPath(adj,a,b)) {
        next.add(canonical([...edges, e]));
      }
    }
  }
  console.log(JSON.stringify({chords:k,orbits:level.size,possibleHallCut:deficient}));
  level = next;
  k++;
}
