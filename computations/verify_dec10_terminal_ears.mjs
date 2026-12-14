// Enumerate admissible ears using disjoint legs to the roots.
// Usage: node verify_dec10_terminal_ears.mjs 12 13
import assert from 'node:assert/strict';

function addEar(g, v, w, d) {
  const h = g.map(a => a.slice());
  for (let i = 1; i <= d; ++i) {
    const z = i === d ? w : h.push([]) - 1;
    h[z].push(v); h[v].push(z); v = z;
  }
  return h;
}

function verify(k) {
  let states = 0, leaves = 0;
  function visit(g) {
    ++states;
    const n = g.length, used = new Uint8Array(n);
    let best;
    for (let v = 0; v < n; ++v) {
      if (g[v].length >= (v < 2 ? 2 : 3)) continue;
      const lens = new Uint32Array(n), legs = Array(n).fill(-1);
      function paths(u, d) {
        lens[u] |= 1 << d;
        if (d === 15) return;
        used[u] = 1;
        for (const z of g[u]) if (!used[z]) paths(z, d + 1);
        used[u] = 0;
      }
      paths(v, 0);
      for (const r of [0, 1]) {
        const s = 1-r;
        if (v === s) continue;
        function second(u, d) {
          legs[u] = Math.max(legs[u], d);
          used[u] = 1;
          for (const z of g[u]) if (!used[z]) second(z, d + 1);
          used[u] = 0;
        }
        function first(u, d) {
          used[u] = 1;
          if (u === v) second(s, d);
          else for (const z of g[u]) if (!used[z] && z !== s) first(z, d+1);
          used[u] = 0;
        }
        first(r, 0);
      }
      const options = [];
      for (let w = 0; w < n; ++w) {
        if (w === v) continue;
        assert(legs[w] >= 0, 'no disjoint legs');
        for (let d = 1; d <= k-legs[w]; ++d) {
          if (d === 1 && g[v].includes(w)) continue;
          if ([4,8,16].some(p => p>d && (lens[w] & 1 << (p-d)))) continue;
          options.push([v,w,d]);
        }
        if (best && options.length >= best.length) break;
      }
      if (!best || options.length < best.length) best = options;
      if (!best.length) break;
    }
    assert(best, 'completed network ' + JSON.stringify(g));
    if (!best.length) ++leaves;
    for (const [v,w,d] of best) visit(addEar(g,v,w,d));
  }
  visit(addEar([[],[]],0,1,k));
  return {k,states,leaves};
}
// Independent direct-graph checker crosscheck_short_terminal_ears.mjs, k=6.
assert.deepEqual(verify(6), {k:6, states:19, leaves:12});
for (const arg of process.argv.slice(2)) {
  const k = Number(arg);
  assert(Number.isSafeInteger(k) && k>=1);
  console.log(verify(k));
}
