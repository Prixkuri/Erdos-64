import { pathToFileURL } from "node:url";

// On the circle the five starts 0, a, e, -e, -a have successive gaps
// a, b, c, b, a, where e=a+b and c=n-2e. Only the five window paths are used.
export function checkTemplate(a, b, c, window, limit = Infinity, maxPower = 32) {
  const e = a + b;
  const n = 2 * e + c;
  if (n < window) return {status: "small", states: 0};
  const shifts = Array.from(new Set([a, e, n - e, n - a]));
  const right = new Int16Array(n).fill(-1);
  const left = new Int16Array(n).fill(-1);
  for (const start of [0, ...shifts]) {
    for (let i = 0; i < window - 1; i++) {
      const x = (start + i) % n;
      const y = (x + 1) % n;
      right[x] = y;
      left[y] = x;
    }
  }
  if (n <= maxPower && !(n & (n - 1)) && right.every(y => y >= 0)) {
    return {status: "excluded", states: 0};
  }
  const options = Array.from({length: window}, (_, x) =>
    shifts.map(shift => (shift + x) % n));
  const match = new Int16Array(n).fill(-1);
  const visited = new Uint8Array(n);
  const distance = new Uint8Array(n);
  const queue = new Int16Array(n);
  let states = 0, deepest = 0;
  function closes(source, target) {
    distance.fill(255);
    let head = 0, tail = 1;
    queue[0] = target;
    distance[target] = 0;
    while (head < tail) {
      const vertex = queue[head++];
      const nextDistance = distance[vertex] + 1;
      if (nextDistance >= maxPower) continue;
      for (const next of [left[vertex], right[vertex], match[vertex]]) {
        if (next < 0 || distance[next] !== 255) continue;
        distance[next] = nextDistance;
        queue[tail++] = next;
      }
    }
    if (distance[source] >= maxPower) return false;
    function exact(vertex, remaining) {
      if (vertex === target) return remaining === 0;
      if (remaining === 0 || distance[vertex] > remaining) return false;
      visited[vertex] = 1;
      const neighbors = [left[vertex], right[vertex], match[vertex]];
      const found = neighbors.some(next =>
        next >= 0 && !visited[next] && exact(next, remaining - 1));
      visited[vertex] = 0;
      return found;
    }
    for (let p = 4; p <= maxPower; p *= 2) {
      if (distance[source] === p - 1) return true;
      if (distance[source] < p - 1 && exact(source, p - 1)) return true;
    }
    return false;
  }
  function visit() {
    states++;
    if (states > limit) return "limit";
    let x = 0;
    while (x < window && match[x] >= 0) x++;
    deepest = Math.max(deepest, x);
    if (x === window) return "survives";
    for (const y of options[x]) {
      if (match[y] >= 0 || closes(x, y)) continue;
      match[x] = y;
      match[y] = x;
      const result = visit();
      if (result !== "excluded") return result;
      match[x] = match[y] = -1;
    }
    return "excluded";
  }
  const status = visit();
  return {status, states, deepest};
}

export function caps(window) {
  return [window + 1, window + 1, 2 * Math.ceil((window + 1) / 2)];
}

export function children(cell, before, after) {
  const starts = cell ?? [2, 0, 0];
  const ends = starts.map((x, i) => cell === null || x === before[i] ? after[i] : x);
  const result = [];
  for (let a = starts[0]; a <= ends[0]; a++) {
    for (let b = starts[1]; b <= ends[1]; b++) {
      for (let c = starts[2]; c <= ends[2]; c += 2) {
        result.push([a, b, c]);
      }
    }
  }
  return result;
}

export function verifyAll() {
  let cells = [null];
  let previousCaps = [];
  for (const window of [14, 20, 28]) {
    const currentCaps = caps(window);
    const survivors = [];
    let count = 0, states = 0;
    for (const parent of cells) {
      for (const cell of children(parent, previousCaps, currentCaps)) {
        const [a, b, c] = cell;
        const order = 2 * (a + b) + c;
        const result = checkTemplate(a, b, c, Math.min(order, window));
        count++;
        states += result.states;
        if (result.status !== "excluded") survivors.push(cell);
      }
    }
    console.log(JSON.stringify({window, count, states, survivors: survivors.length}));
    cells = survivors;
    previousCaps = currentCaps;
  }
  return cells.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!verifyAll()) process.exitCode = 1;
}
