import assert from "node:assert/strict";
import {caps, children} from "./verify_hamiltonian_two_span_universal.mjs";

// Every required vertex needs one of the two chord spans. A chosen target
// may already support any number of chords.
function canCover(n, a, e, width, centers) {
  const m = Math.min(n, width);
  const shifts = [...new Set([a, e, n-e, n-a])];
  const starts = new Set(centers.flatMap(h => [0, ...shifts].map(d => (h+d)%n)));
  const paths = Array.from({length:n}, () => new Set());
  for (const h of starts) {
    for (let i = 0; i < m-1; i++) {
      const u = (h+i)%n, v = (u+1)%n;
      paths[u].add(v);
      paths[v].add(u);
    }
  }
  if ([4,8,16,32].includes(n) && paths.every(row => row.size === 2)) {
    return {survives:false, states:0};
  }
  const required = [...new Set(Array.from({length:m}, (_, i) =>
    centers.map(h => (h+i)%n)).flat())];
  const neighbors = paths.map(row => [...row]);
  const options = Array.from({length:n}, (_, u) => shifts.map(d => (u+d)%n));
  const covered = new Uint8Array(n);
  const seen = new Uint8Array(n);
  const distance = new Int16Array(n);
  const queue = new Int16Array(n);
  function closes(start, end) {
    distance.fill(999);
    distance[end] = 0;
    queue[0] = end;
    let head = 0, tail = 1;
    while (head < tail) {
      const u = queue[head++], d = distance[u]+1;
      if (d > 31) continue;
      for (const v of neighbors[u]) {
        if (distance[v] <= d) continue;
        distance[v] = d;
        queue[tail++] = v;
      }
    }
    function visit(u, steps) {
      if (u === end) return steps === 3 || steps === 7 || steps === 15 || steps === 31;
      if (steps + distance[u] > 31) return false;
      seen[u] = 1;
      const found = neighbors[u].some(v => !seen[v] && visit(v, steps+1));
      seen[u] = 0;
      return found;
    }
    return visit(start, 0);
  }
  let states = 0;
  function search() {
    states++;
    const u = required.find(v => covered[v] === 0);
    if (u === undefined) return true;
    for (const v of options[u]) {
      if (closes(u, v)) continue;
      neighbors[u].push(v);
      neighbors[v].push(u);
      covered[u]++;
      covered[v]++;
      if (search()) return true;
      covered[u]--;
      covered[v]--;
      neighbors[u].pop();
      neighbors[v].pop();
    }
    return false;
  }
  return {survives:search(), states};
}

// Successive gaps for five window starts are a, b, c, b, a.
for (const parity of [0,1]) {
  let cells = [[2,0,parity]], previous = [2,0,parity];
  for (const width of [14,20,26]) {
    const current = caps(width), remaining = [];
    current[2] = 2*Math.ceil((width+1-parity)/2)+parity;
    let cases = 0, states = 0;
    for (const parent of cells) {
      for (const cell of children(parent, previous, current)) {
        const [a,b,c] = cell;
        if (b === 1 || c === 1 || (a === 2 && c === 3)) continue;
        const e = a+b, n = 2*e+c;
        const result = canCover(n, a, e, width, [0]);
        cases++;
        states += result.states;
        if (result.survives) remaining.push(cell);
      }
    }
    console.log(JSON.stringify({parity,width,cases,states,remaining:remaining.length}));
    cells = remaining;
    previous = current;
  }
  assert.equal(cells.length, 0, JSON.stringify(cells));
}

// With consecutive spans, all retained points have coordinates ia+j, where
// |i| <= 2 and -1 <= j <= width. A short residue determines each coincidence.
function verifyResidues(consecutive) {
  const width = consecutive ? 8 : 13;
  const radius = consecutive ? 13 : 27;
  const multiples = consecutive ? [1,2,3,4] : [2,4];
  const representatives = new Map();
  for (let n = consecutive ? 6 : 5; n <= 8*radius+10; n += consecutive ? 1 : 2) {
    for (let a = 2; a + (consecutive ? 1 : 0) <= n/2; a++) {
      const signature = [];
      if (n <= 2*radius) signature.push(n);
      for (const k of multiples) {
        let offset = k*a%n;
        if (offset > n/2) offset -= n;
        signature.push(Math.abs(offset) <= radius ? offset : "far");
      }
      const key = signature.join(",");
      if (!representatives.has(key)) representatives.set(key, [n,a]);
    }
  }
  let states = 0;
  for (const [n,a] of representatives.values()) {
    const e = consecutive ? a+1 : (n-1)/2;
    const centers = consecutive ? [0,a,n-a] : [0,e];
    const result = canCover(n,a,e,width,centers);
    assert.equal(result.survives, false, 'surviving spans at ' + [n,a,e]);
    states += result.states;
  }
  console.log(JSON.stringify({width,templates:representatives.size,states,remaining:0}));
}
verifyResidues(true);
verifyResidues(false);

// For spans 2 and (n-3)/2, doubled coordinates of all retained vertices
// lie in [-7,28]. For n>35 they have exactly the integer identifications.
let states = 0;
for (let n = 7; n <= 37; n += 2) {
  const e = (n-3)/2;
  const result = canCover(n,2,e,13,[0,e]);
  assert.equal(result.survives, false, 'surviving spans at ' + [n,2,e]);
  states += result.states;
}
console.log(JSON.stringify({width:13,templates:16,states,remaining:0}));
