// Each path has d vertices. Traverse every prefix of a permutation unless
// a concrete cycle in that prefix already has one of the forbidden lengths.
function search(d, lengths) {
  const graph = Array.from({length:2*d}, () => []);
  for (const start of [0, d]) {
    for (let i = 1; i < d; i++) {
      graph[start+i-1].push(start+i);
      graph[start+i].push(start+i-1);
    }
  }
  const used = new Uint8Array(d), visited = new Uint8Array(2*d);
  const maxSteps = Math.min(2*d-1, Math.max(...lengths)-1);
  const targets = new Set(lengths.map(length => length-1));
  function closes(source, target) {
    function walk(u, steps) {
      if (u === target) return targets.has(steps);
      if (steps === maxSteps) return false;
      visited[u] = 1;
      const found = graph[u].some(v => !visited[v] && walk(v, steps+1));
      visited[u] = 0;
      return found;
    }
    return walk(source, 0);
  }
  let prefixes = 0;
  const permutation = [];
  function extend(x) {
    prefixes++;
    if (x === d) return true;
    for (let y = 0; y < d; y++) {
      if (used[y] || closes(x, d+y)) continue;
      graph[x].push(d+y);
      graph[d+y].push(x);
      used[y] = 1;
      permutation.push(y);
      if (extend(x+1)) return true;
      permutation.pop();
      used[y] = 0;
      graph[x].pop();
      graph[d+y].pop();
    }
    return false;
  }
  const survives = extend(0);
  return {d, prefixes, avoids:survives ? permutation : null};
}

for (let d = 2; d <= 12; d++) {
  const result = search(d, [4, 8, 16]);
  console.log(JSON.stringify(result));
  if (result.avoids !== null) throw Error("unexpected complete permutation");
}
