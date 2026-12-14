// Leaf-block search. Each assumed longest cycle has length c. A newly added
// ear of length k gives one cycle of length k+d for every old endpoint path d.
// Run: node foundry-circumference.mjs [largest circumference to test] [allowed degree-two vertices]
const ceiling = Number(process.argv[2] ?? 16);
const exceptionLimit = Number(process.argv[3] ?? 1);
if (!Number.isInteger(ceiling) || ceiling < 3 || ceiling > 25) {
  throw Error('Choose a largest circumference between 3 and 25.');
}
if (exceptionLimit !== 1 && exceptionLimit !== 2) {
  throw Error('Choose one or two allowed degree-two vertices.');
}

function exclude(c) {
  const graph = Array.from({length: c}, (_, i) => new Set([(i + c - 1) % c, (i + 1) % c]));
  const seen = new Set();
  let calls = 0;
  let maxOrder = c;
  const fullMask = (1 << (c + 1)) - 2; // bits 1 through c
  const forbidden = Array.from({length: c + 1}, (_, d) => {
    let mask = 0;
    for (let k = 1; k <= c; k++) {
      if (k + d === 4 || k + d === 8 || k + d > c || (k === 1 && d === 1)) mask |= 1 << k;
    }
    return mask;
  });

  function allowedEars(v) {
    const masks = Array(graph.length).fill(fullMask);
    const used = new Uint8Array(graph.length);
    function walk(u, distance) {
      if (distance > 0) masks[u] &= ~(forbidden[distance] ?? fullMask);
      used[u] = 1;
      for (const next of graph[u]) {
        if (!used[next]) walk(next, distance + 1);
      }
      used[u] = 0;
    }
    walk(v, 0);
    const options = [];
    for (let w = 0; w < graph.length; w++) {
      if (w === v) continue;
      for (let k = 1; k <= c; k++) {
        if (masks[w] & (1 << k)) options.push([w, k]);
      }
    }
    return options;
  }

  function visit(exceptions) {
    calls++;
    maxOrder = Math.max(maxOrder, graph.length);
    const key = exceptions.join(',') + ':' + graph.map((neighbors, u) =>
      [...neighbors].filter(v => v > u).sort((a, b) => a - b).join('.')).join('|');
    if (seen.has(key)) return;
    seen.add(key);

    let root, best;
    for (let v = 0; v < graph.length; v++) {
      if (exceptions.includes(v) || graph[v].size >= 3) continue;
      const choices = allowedEars(v);
      if (!best || choices.length < best.length) {
        root = v;
        best = choices;
      }
      if (choices.length === 0) break;
    }
    if (!best) throw Error('Surviving block: ' + JSON.stringify(graph.map(row => [...row])));
    if (exceptions.length < exceptionLimit) visit([...exceptions, root]);
    for (const [w, k] of best) {
      const oldOrder = graph.length;
      let prev = root;
      for (let j = 1; j < k; j++) {
        const next = graph.length;
        graph.push(new Set([prev]));
        graph[prev].add(next);
        prev = next;
      }
      graph[prev].add(w);
      graph[w].add(prev);
      visit(exceptions);
      graph[w].delete(prev);
      graph[root].delete(k === 1 ? w : oldOrder);
      graph.length = oldOrder;
    }
  }
  visit([]);
  return {circumference: c, states: seen.size, calls, maxOrder};
}

for (let c = 3; c <= ceiling; c++) {
  if (c !== 4 && c !== 8) console.log(JSON.stringify(exclude(c)));
}
