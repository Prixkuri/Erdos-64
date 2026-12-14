import assert from "node:assert/strict";

const isPower = n => n > 0 && (n & (n - 1)) === 0;
const shifts = q => q === 2 ? [0, 1, 2, 4] : Array.from({length: q + 1}, (_, i) => i);
const add = (a, b) => a.map((v, i) => v + b[i]);
const shift = (p, k) => p.map((v, i) => i === 0 ? v + k : v);

// Each length is an affine form in nonnegative input integers. The first
// coefficient is the constant. An unfixed positive gap has the form 1+x.
function orderedLengths(minimum, variableMinimum, fixedGap, gap) {
  const nvars = variableMinimum ? 3 : 2;
  const first = Array(nvars + 1).fill(0);
  first[0] = minimum;
  let next = 1;
  if (variableMinimum) first[next++] = 1;
  const lengths = [first];
  for (let i = 0; i < 3; i++) {
    const p = shift(lengths[i], i === fixedGap ? gap : 1);
    if (i !== fixedGap) p[next++]++;
    lengths.push(p);
  }
  return lengths;
}

// Test one infinite parameter family by reading simultaneous binary digits,
// least significant first. Only an explicitly present power in a clause
// certifies it. The inequalities concern the sign of the final carry.
function exclude(lengths, variableMinimum) {
  const forms = [], indices = new Map(), clauses = [], forbidden = [];
  function atom(p, mode = "power") {
    const key = mode + p.join(",");
    if (indices.has(key)) return indices.get(key);
    const i = forms.length;
    indices.set(key, i);
    forms.push({p, mode});
    return i;
  }
  function powerClause(candidates) {
    const isConstant = p => p.slice(1).every(c => c === 0);
    if (candidates.some(p => isConstant(p) && isPower(p[0]))) return;
    clauses.push([...new Set(candidates.filter(p => !isConstant(p)).map(p => atom(p)))]);
  }
  powerClause(lengths);
  powerClause(lengths.map(p => shift(p, 1)));
  for (const p of lengths) forbidden.push(atom(shift(p, 2)));
  if (!variableMinimum) {
    clauses.push([atom(shift(lengths[3], -58), "nonnegative")]);
    clauses.push([atom(lengths[2].map((v, i) => 2 * v - lengths[3][i]), "nonnegative")]);
  }
  const extra = new Map([[6, [3]], [9, [6]], [13, [10]]]);
  let sums = [lengths[0].map(() => 0)];
  const maxCopies = variableMinimum ? 5 : 13;
  for (let q = 1; q <= maxCopies; q++) {
    const distinct = new Map();
    for (const a of sums) for (const b of lengths) {
      const p = add(a, b);
      distinct.set(p.join(","), p);
    }
    sums = [...distinct.values()];
    if (q < 2) continue;
    const offsets = q <= 5 ? shifts(q) : (extra.get(q) ?? []);
    for (const j of offsets) powerClause(sums.map(p => shift(p, j)));
  }

  // State 0 is dead. The carry plus 128 fits comfortably here: the lowest
  // initial carry is >= -58; coefficients and constants bound it thereafter.
  const encode = (carry, seen) => 2 * (128 + carry) + seen;
  for (const {p} of forms) {
    assert(p[0] >= -58 && p[0] <= 180);
    assert(p.slice(1).reduce((total, v) => total + Math.abs(v), 0) <= 50);
  }
  const nvars = lengths[0].length - 1;
  const columns = Array.from({length: 2 ** nvars}, (_, mask) => forms.map(({p}) =>
    p.slice(1).reduce((total, v, i) => total + v * ((mask >> i) & 1), 0)));
  const start = Uint16Array.from(forms, ({p}) => encode(p[0], 0));
  const key = state => Buffer.from(state.buffer).toString("base64");
  const visited = new Set([key(start)]);
  const queue = [start];
  for (let head = 0; head < queue.length; head++) {
    const state = queue[head];
    function accepts(i) {
      if (state[i] === 0) return false;
      const carry = (state[i] >> 1) - 128;
      if (forms[i].mode === "nonnegative") return carry >= 0;
      return (state[i] & 1) ? carry === 0 : isPower(carry);
    }
    assert(!(clauses.every(group => group.some(accepts)) && !forbidden.some(accepts)),
      "A parameter tuple satisfies all conditions");
    for (const column of columns) {
      const successor = new Uint16Array(state.length);
      for (let i = 0; i < state.length; i++) {
        if (!state[i]) continue;
        const total = (state[i] >> 1) - 128 + column[i];
        const bit = total & 1, seen = state[i] & 1;
        if (forms[i].mode === "nonnegative") successor[i] = encode(total >> 1, 0);
        else if (!(bit && seen)) successor[i] = encode(total >> 1, bit | seen);
      }
      if (clauses.some(group => !group.some(i => successor[i]))) continue;
      const id = key(successor);
      if (!visited.has(id)) {
        visited.add(id);
        queue.push(successor);
      }
    }
  }
  return queue.length;
}

for (const minimum of [6, 3, 4, 5]) {
  const counts = [];
  for (let fixed = 0; fixed < 3; fixed++) for (const gap of [1, 2]) {
    const variable = minimum === 6;
    counts.push(exclude(orderedLengths(minimum, variable, fixed, gap), variable));
  }
  console.log(minimum, counts);
}

function survives(lengths) {
  if (lengths[3] > 2 * lengths[2] || lengths[3] < 10) return false;
  if (!lengths.some((v, i) => i > 0 && v - lengths[i - 1] <= 2)) return false;
  if (!lengths.some(isPower) || !lengths.some(v => isPower(v + 1))) return false;
  if (lengths.some(v => isPower(v + 2))) return false;
  let sums = new Set([0]);
  for (let q = 1; q <= 13; q++) {
    const next = new Set();
    for (const a of sums) for (const b of lengths) next.add(a + b);
    sums = next;
    if (q < 2) continue;
    for (const j of shifts(q)) {
      if (![...sums].some(s => isPower(s + j))) return false;
    }
  }
  return true;
}
const finite = [];
for (const a of [3, 4, 5]) for (let b = a + 1; b <= 55; b++) {
  for (let c = b + 1; c <= 56; c++) for (let d = c + 1; d <= 57; d++) {
    if (survives([a, b, c, d])) finite.push([a, b, c, d]);
  }
}
assert.equal(finite.length, 16);
const shortList = finite.filter(lengths => {
  const [, , second, longest] = lengths;
  return longest < 2 * second &&
    (longest !== 2 * second - 1 || second < 6);
});
assert.equal(shortList.length, 11);
// The five explicit completions in the proof. Rows give (number of copies
// traversed, number of extra edges) on every possible kind of external cycle.
const completions = [
  [[4, 6]],
  [[8, 10]],
  [[0, 3], [2, 5], [2, 6]],
  [[1, 2], [1, 3], [2, 3]],
  [[2, 3], [1, 5], [3, 6], [5, 7]],
];
function completionAvoidsPowers(lengths, cycles) {
  let sums = new Set([0]);
  const maximum = Math.max(...cycles.map(([copies]) => copies));
  for (let q = 0; q <= maximum; q++) {
    for (const [copies, extra] of cycles) {
      if (copies === q && [...sums].some(a => isPower(a + extra))) return false;
    }
    const next = new Set();
    for (const a of sums) for (const length of lengths) next.add(a + length);
    sums = next;
  }
  return true;
}
const remaining = shortList.filter(lengths =>
  !completions.some(cycles => completionAvoidsPowers(lengths, cycles)));
assert.equal(remaining.length, 5);
console.log(JSON.stringify(remaining));
