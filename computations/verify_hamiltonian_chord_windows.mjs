// Enumerate the possible short partners of every vertex in a fixed window.
function checkWindow(width, count) {
  const order = count + 2 * width;
  const partner = Array(order).fill(-1);
  const visiting = new Uint8Array(order);
  let states = 0;
  let deepest = 0;

  function createsForbiddenCycle(source, target) {
    function search(vertex, length) {
      if (vertex === target) return length === 3 || length === 7 || length === 15;
      if (length === 15 || Math.abs(vertex - target) > (15 - length) * width) return false;
      visiting[vertex] = 1;
      const neighbors = [vertex - 1, vertex + 1, partner[vertex]];
      const found = neighbors.some(next =>
        next >= 0 && next < order && !visiting[next] && search(next, length + 1));
      visiting[vertex] = 0;
      return found;
    }
    return search(source, 0);
  }

  function extend() {
    states++;
    let vertex = width;
    while (vertex < width + count && partner[vertex] >= 0) vertex++;
    if (vertex === width + count) return true;
    deepest = Math.max(deepest, vertex - width);
    for (let other = vertex - width; other <= vertex + width; other++) {
      if (Math.abs(vertex - other) < 2 || partner[other] >= 0) continue;
      if (createsForbiddenCycle(vertex, other)) continue;
      partner[vertex] = other;
      partner[other] = vertex;
      if (extend()) return true;
      partner[vertex] = -1;
      partner[other] = -1;
    }
    return false;
  }
  const survives = extend();
  return {width, count, states, deepest, survives};
}

for (const [width, count] of [[10, 26], [11, 27]]) {
  const result = checkWindow(width, count);
  console.log(JSON.stringify(result));
  if (result.survives) process.exitCode = 1;
}
