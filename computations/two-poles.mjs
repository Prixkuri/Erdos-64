// node two-poles.mjs N [number of internal degree-four vertices]
// Terminals 0 and 1 have degree two. Other vertices have degree three or four.
const order = Number(process.argv[2]);
const four = Number(process.argv[3] ?? 0);
if (!Number.isInteger(order) || order < 4 || order > 30 ||
    !Number.isInteger(four) || four < 0 || four > order - 2) {
  throw new Error('Expected 4 <= N <= 30 and 0 <= four <= N-2');
}
const adj = Array.from({length: order}, () => []);
const masks = new Uint32Array(order);
const spectra = new Map();

// With the new edge xy, each new cycle is an old simple x-y path plus xy.
function forbiddenPath(v, y, seen, length) {
  if (v === y) {
    const cycle = length + 1;
    return cycle >= 4 && (cycle & (cycle - 1)) === 0;
  }
  if (length >= 2**Math.floor(Math.log2(order))-1) return false;
  for (const w of adj[v]) {
    if (!(seen & (1 << w)) && forbiddenPath(w, y, seen | (1 << w), length + 1)) return true;
  }
  return false;
}

function record() {
  const lengths = new Set();
  const reached = new Set();
  function visit(v, seen, length) {
    reached.add(v);
    // Continue past 1 for the connectivity check. Record only on first arrival.
    if (v === 1) lengths.add(length + 1);
    for (const w of adj[v]) {
      if (!(seen & (1 << w))) visit(w, seen | (1 << w), length + 1);
    }
  }
  visit(0, 1, 0);
  if (reached.size !== order) return;
  const key = [...lengths].sort((a,b) => a-b).join(',');
  if (!spectra.has(key)) spectra.set(key, adj.map(row => [...row]));
}

// Introduce nonterminals in order of first discovery, with ties in any order.
// Their target degrees are chosen when their adjacency lists are finalized.
function vertex(v, discovered, usedFour) {
  if (v === order) {
    if (usedFour === four) record();
    return;
  }
  if (v >= discovered) return;
  const targets = v < 2 ? [2] : [3,4];
  for (const target of targets) {
    const newFour = usedFour + Number(target === 4);
    if (newFour > four || newFour + Math.min(order-2, order-v-1) < four) continue;
    function choose(first, known, left) {
      if (left === 0) {
        vertex(v + 1, known, newFour);
        return;
      }
      for (let w = first; w <= known && w <= order - left; w++) {
        // The two marked terminals keep their labels. Other unprocessed
        // vertices with identical earlier neighbors can exchange labels.
        if (w > 2 && w > first && w < known && masks[w] === masks[w-1]) continue;
        const cap = w < 2 ? 2 : newFour === four ? 3 : 4;
        if (adj[w].length >= cap || (adj[w].length && forbiddenPath(v, w, 1 << v, 0))) continue;
        adj[v].push(w);
        adj[w].push(v);
        masks[v] ^= 1 << w;
        masks[w] ^= 1 << v;
        choose(w + 1, Math.max(known, w + 1), left - 1);
        masks[w] ^= 1 << v;
        masks[v] ^= 1 << w;
        adj[w].pop();
        adj[v].pop();
      }
    }
    if (target >= adj[v].length) choose(v + 1, discovered, target - adj[v].length);
  }
}

vertex(0, 2, 0);
console.log(JSON.stringify({order, four, spectra:Object.fromEntries(spectra)}));
