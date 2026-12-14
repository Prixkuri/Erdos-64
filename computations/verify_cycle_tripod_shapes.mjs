// The leaf gaps are x <= y <= z. At each central vertex any of the six
// rotations/reflections of that triple is an admissible star.
function checkWindow(x, y, z, width, maxPower, longestEven) {
  const order = x + y + z;
  const window = Math.min(order, width);
  const leaves = [0, x, x + y];
  const adjacency = Array.from({length: order + window}, () => []);
  for (const a of leaves) {
    for (const b of leaves) {
      const start = (a - b + order) % order;
      for (let i = 0; i < window - 1; i++) {
        const u = (start + i) % order, v = (u + 1) % order;
        if (!adjacency[u].includes(v)) {
          adjacency[u].push(v);
          adjacency[v].push(u);
        }
      }
    }
  }
  if (order <= maxPower && (order & (order - 1)) === 0 &&
      adjacency.slice(0, order).every(edges => edges.length === 2)) {
    return {survives: false, states: 0};
  }
  const options = Array.from({length: window}, (_, i) =>
    [1, -1].flatMap(sign => leaves.map(a =>
      leaves.map(b => (i + sign * (b - a) + order) % order))));
  const occupied = new Uint8Array(order);
  const selected = [];
  const visited = new Uint8Array(adjacency.length);
  const distance = new Int16Array(adjacency.length);
  const queue = new Int16Array(adjacency.length);
  let states = 0;

  function extendsCycle(ends) {
    const hasAdjacentLeaves = vertices => vertices.some(v => vertices.includes((v + 1) % order));
    for (const other of selected) {
      if (hasAdjacentLeaves(ends) && hasAdjacentLeaves(other)) return true;
      for (const direction of [1, -1]) {
        const count = ends.filter(v => other.includes((v + direction + order) % order)).length;
        if (count >= 2) return true;
      }
    }
    return false;
  }

  function closes(source, target) {
    distance.fill(-1);
    distance[target] = 0;
    queue[0] = target;
    let head = 0, tail = 1;
    while (head < tail) {
      const u = queue[head++];
      for (const v of adjacency[u]) {
        if (distance[v] !== -1) continue;
        distance[v] = distance[u] + 1;
        queue[tail++] = v;
      }
    }
    if (distance[source] < 0) return false;
    function exact(u, remaining) {
      if (u === target) return remaining === 0;
      if (remaining === 0 || distance[u] > remaining) return false;
      visited[u] = 1;
      const found = adjacency[u].some(v => !visited[v] && exact(v, remaining - 1));
      visited[u] = 0;
      return found;
    }
    for (let power = 4; power <= maxPower; power *= 2) {
      if (distance[source] <= power - 2 && exact(source, power - 2)) return true;
    }
    return false;
  }

  function visit(depth) {
    states++;
    let i = 0;
    while (i < window && occupied[i]) i++;
    if (i === window) return true;
    for (const ends of options[i]) {
      if (ends.some(v => occupied[v])) continue;
      if (longestEven && extendsCycle(ends)) continue;
      if (closes(ends[0], ends[1]) || closes(ends[1], ends[2]) ||
          closes(ends[0], ends[2])) continue;
      const center = order + depth;
      for (const v of ends) {
        occupied[v] = 1;
        adjacency[v].push(center);
        adjacency[center].push(v);
      }
      selected.push(ends);
      if (visit(depth + 1)) return true;
      selected.pop();
      for (const v of ends) {
        occupied[v] = 0;
        adjacency[v].pop();
      }
      adjacency[center].length = 0;
    }
    return false;
  }
  return {survives: visit(0), states};
}

function gaps(region, a, b, c) {
  const x = region === 0 ? a : a + c;
  const y = x + b;
  return [x, y, region === 0 ? x + y + c : y + a];
}

function verify(windows, maxPower, minGap, longestEven = false) {
  let cells = [[0, 1, 0, 0], [1, 0, 0, 1]];
  let previousCap = -1;
  for (const window of windows) {
    const cap = window + 1, next = [];
    let checked = 0, states = 0;
    for (const [region, a0, b0, c0] of cells) {
      const upper = value => previousCap < 0 || value === previousCap ? cap : value;
      for (let a = a0; a <= upper(a0); a++) {
        for (let b = b0; b <= upper(b0); b++) {
          for (let c = c0; c <= upper(c0); c++) {
            const [x, y, z] = gaps(region, a, b, c);
            if (x < minGap) continue;
            checked++;
            const result = checkWindow(x, y, z, window, maxPower, longestEven);
            states += result.states;
            if (result.survives) next.push([region, a, b, c]);
          }
        }
      }
    }
    console.log(JSON.stringify({maxPower, minGap, longestEven, window, checked, states, survivors: next.length}));
    cells = next;
    previousCap = cap;
    if (!cells.length) break;
  }
  return cells.length === 0;
}

// Contract each circle arc between successive leaves to a weighted edge.
function checkExample(order, stars, distinctLengths, largestEven, expectedPowers) {
  const points = stars.flat().sort((a, b) => a - b);
  if (new Set(points).size !== points.length) return false;
  const graph = new Map(points.map(v => [v, []]));
  function add(u, v, length) {
    graph.get(u).push([v, length]);
    graph.get(v).push([u, length]);
  }
  for (let i = 0; i < points.length; i++) {
    const u = points[i], v = points[(i + 1) % points.length];
    add(u, v, (v - u + order) % order);
  }
  stars.forEach((ends, i) => {
    graph.set(order + i, []);
    for (const v of ends) add(order + i, v, 1);
  });
  const lengths = new Set(), seen = new Set();
  function walk(start, u, length) {
    for (const [v, weight] of graph.get(u)) {
      if (v === start && seen.size >= 3) lengths.add(length + weight);
      if (v <= start || seen.has(v)) continue;
      seen.add(v);
      walk(start, v, length + weight);
      seen.delete(v);
    }
  }
  for (const v of graph.keys()) {
    seen.add(v);
    walk(v, v, 0);
    seen.delete(v);
  }
  const powers = [...lengths].filter(l => (l & (l - 1)) === 0).sort((a, b) => a - b);
  return lengths.size === distinctLengths &&
    Math.max(...[...lengths].filter(l => l % 2 === 0)) === largestEven &&
    String(powers) === String(expectedPowers);
}

const general = verify([7, 10, 11, 12], 32, 1);
const separated = verify([7, 8, 9], 16, 2);
const longest = verify([4, 5], 16, 1, true);
const sharpFour = checkExample(836,
  [[0,115,425], [722,1,311], [413,528,2], [3,118,428]], 172, 836, []);
const sharpEight = checkExample(718,
  [[0,178,410], [541,1,233], [310,488,2], [3,181,413], [4,182,414],
   [313,491,5], [546,6,238], [7,185,417]], 334, 720, [64,128,256,512]);
const sharpEleven = checkExample(666,
  [[0,1,269], [3,2,400], [4,5,273], [7,6,404], [8,9,277], [407,408,10]], 128, 672, []);
console.log(JSON.stringify({sharpFour, sharpEight, sharpEleven}));
if (![general, separated, longest, sharpFour, sharpEight, sharpEleven].every(Boolean)) process.exitCode = 1;
