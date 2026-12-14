// Enumerate perfect matchings of two cycles. The target is length 4 or n+4,
// using two or four matching edges. Each run uses a separate search.
const n = Number(process.argv[2] ?? 28);
if (!Number.isInteger(n) || n < 4) throw new Error("Expected an integer n >= 4");
const labels = Array.from({ length: n }, (_, i) => i);
const residue = (x) => ((x % n) + n) % n;
const short = (x) => Math.min(residue(x), residue(-x));
const target = (length) => length === 4 || length === n + 4;

// For each of the two disjoint arc-pair choices on a rail, record its
// combined length and the label paired with label 0. The partner identifies
// a perfect matching of four labels uniquely.
function sortedArcPairs(coordinates) {
  const order = [0, 1, 2, 3].sort((a, b) => coordinates[a] - coordinates[b]);
  const [a, b, c, d] = order.map((i) => coordinates[i]);
  const firstLength = b - a + d - c;
  const position = order.indexOf(0);
  const firstPartner = order[position ^ 1];
  const secondPartner = order[(position % 2 === 0 ? position + 3 : position + 1) % 4];
  return [[firstLength, firstPartner], [n - firstLength, secondPartner]];
}

function directSearch() {
  const image = Array(n).fill(-1);
  const placed = [0];
  const used = new Set([0]);
  image[0] = 0;
  let states = 0;
  function allowed(row, value) {
    if (used.has(value)) return false;
    for (const old of placed) {
      const r = Math.abs(row - old), b = Math.abs(value - image[old]);
      for (const x of [r, n - r]) {
        for (const y of [b, n - b]) if (target(2 + x + y)) return false;
      }
      // The proved short equal-arc bound is used only by this search.
      const d = short(r);
      if (d === short(b) && d < n / 2 &&
          n * n - 7 * n * d + 7 * d * d + 6 * d - 1 > 0) return false;
    }
    for (let k = 2; k < placed.length; k++) {
      for (let j = 1; j < k; j++) {
        for (let i = 0; i < j; i++) {
          const [a, b, c] = [placed[i], placed[j], placed[k]];
          const red = sortedArcPairs([a, b, c, row]);
          const blue = sortedArcPairs([image[a], image[b], image[c], value]);
          for (const [r, rp] of red) {
            for (const [s, sp] of blue) if (rp !== sp && target(r + s + 4)) return false;
          }
        }
      }
    }
    return true;
  }
  function visit() {
    states++;
    if (placed.length === n) return true;
    let row, choices;
    for (const r of labels) {
      if (image[r] !== -1) continue;
      const available = labels.filter((y) => allowed(r, y));
      if (available.length === 0) return false;
      if (!choices || available.length < choices.length) {
        row = r;
        choices = available;
      }
    }
    for (const y of choices) {
      image[row] = y;
      placed.push(row);
      used.add(y);
      if (visit()) return true;
      used.delete(y);
      placed.pop();
      image[row] = -1;
    }
    return false;
  }
  return { survivor: visit() ? image : null, states };
}

// The second search starts the cyclic order at the first of four labeled
// points. With the other offsets u,v,w, the increasing alternating gap sum
// is min + max - middle. Its complementary choice has length n minus this.
function normalizedSearch() {
  const offsets = labels.map((x) => labels.map((y) => residue(y - x)));
  const square = n * n;
  const codes = new Uint32Array(n ** 3);
  for (const u of labels.slice(1)) for (const v of labels.slice(1)) for (const w of labels.slice(1)) {
    if (u === v || u === w || v === w) continue;
    const small = Math.min(u, v, w), large = Math.max(u, v, w);
    const length = 2 * (small + large) - u - v - w;
    const near = small === u ? 1 : small === v ? 2 : 3;
    const far = large === u ? 1 : large === v ? 2 : 3;
    codes[u * square + v * n + w] = 16 * length + 4 * near + far;
  }
  const incompatible = Array.from({ length: 16 * n }, () => new Uint8Array(16 * n));
  for (let a = 1; a < n; a++) for (let b = 1; b < n; b++) {
    for (let i = 1; i <= 3; i++) for (let j = 1; j <= 3; j++) {
      for (let k = 1; k <= 3; k++) for (let l = 1; l <= 3; l++) {
        if ((a === b && (i !== l || j !== k)) ||
            (a + b === n && (i !== k || j !== l))) {
          incompatible[16 * a + 4 * i + j][16 * b + 4 * k + l] = 1;
        }
      }
    }
  }
  function code(a, b, c, d) {
    const v = offsets[a];
    return codes[v[b] * square + v[c] * n + v[d]];
  }
  // A two-rung 4 or n+4 exists exactly when some signed diagonal labels
  // of the endpoints differ by 2 modulo n.
  function pairForbidden(redGap, blueGap) {
    return short(redGap + blueGap) === 2 || short(redGap - blueGap) === 2;
  }
  const placed = [], image = Array(n).fill(-1);
  let states = 0;
  function visit(domains, minSpan) {
    states++;
    if (placed.length === n) return true;
    let r = -1;
    for (const i of labels) {
      if (image[i] === -1 && (r < 0 || domains[i].length < domains[r].length)) r = i;
    }
    const previousPairs = [];
    for (let i = 0; i < placed.length; i++) {
      for (let j = i + 1; j < placed.length; j++) previousPairs.push([placed[i], placed[j]]);
    }
    for (const y of domains[r]) {
      image[r] = y;
      const next = domains.slice();
      let dead = false;
      for (const z of labels) {
        if (image[z] !== -1) continue;
        const gap = offsets[r][z];
        const adjacent = gap === 1 || gap === n - 1;
        let candidates = domains[z].filter((w) => w !== y &&
          !pairForbidden(gap, offsets[y][w]) && (!adjacent || short(w - y) >= minSpan));
        for (const [i, j] of previousPairs) {
          const red = incompatible[code(i, j, r, z)];
          candidates = candidates.filter((w) => !red[code(image[i], image[j], y, w)]);
          if (candidates.length === 0) break;
        }
        if (candidates.length === 0) {
          dead = true;
          break;
        }
        next[z] = candidates;
      }
      placed.push(r);
      if (!dead && visit(next, minSpan)) return true;
      placed.pop();
      image[r] = -1;
    }
    return false;
  }
  // Rotate the red rail so that the edge 0--1 has smallest blue span.
  // A blue rotation and, if needed, a reflection give images 0,minSpan.
  for (let minSpan = 1; minSpan <= n / 2; minSpan++) {
    if (pairForbidden(1, minSpan)) continue;
    const domains = labels.map((r) => r === 0 ? [0] : r === 1 ? [minSpan] : labels);
    if (visit(domains, minSpan)) return { survivor: image, states };
  }
  return { survivor: null, states };
}

const primary = directSearch();
const independent = normalizedSearch();
console.log(JSON.stringify({ n, primary, independent }));
if (Boolean(primary.survivor) !== Boolean(independent.survivor)) {
  throw new Error("The independent searches disagree");
}
