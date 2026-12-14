// Enumerate connected simple one-port graphs, fixing the degree-two vertex at 0.
// The optional first-neighbour flag partitions the search by whether 1 and 2 meet.
const n = Number(process.argv[2]);
const triangle = process.argv[3];
const orderTies = process.argv[4] === "--order-ties";
if (!Number.isInteger(n) || !(n % 2) || n < 3 || n > 31 || !["all", "yes", "no"].includes(triangle))
  throw Error("node check_one_port.mjs ODD_ORDER all|yes|no [--order-ties] (maximum 31)");
const adj = new Int32Array(n);
const degree = new Uint8Array(n);
let branches = 0, solutions = 0;

function forbiddenPath(v, t, visited, length) {
  if (v === t) return length === 3 || length === 7 || length === 15;
  if (length >= 15) return false;
  let moves = adj[v] & ~visited;
  while (moves) {
    const bit = moves & -moves;
    moves ^= bit;
    if (forbiddenPath(31 - Math.clz32(bit), t, visited | bit, length + 1)) return true;
  }
  return false;
}

function fill(v, known) {
  if (v === n) {
    if (!solutions) console.log("witness", JSON.stringify([...adj]));
    solutions++;
    return;
  }
  if (v === known) return;
  if (v === 2 && triangle !== "all" && Boolean(adj[1] & 4) !== (triangle === "yes")) return;
  branches++;
  function choose(first, seen, left) {
    if (!left) { fill(v + 1, seen); return; }
    for (let w = first; w <= seen && w <= n - left; w++) {
      // Known, unprocessed columns with the same earlier incidences may be
      // ordered with this row's neighbours first. Their discovery row agrees.
      if (orderTies && w > first && w < seen && adj[w] === adj[w-1]) continue;
      if (degree[w] === 3 || (degree[w] && forbiddenPath(v, w, 1 << v, 0))) continue;
      adj[v] ^= 1 << w;
      adj[w] ^= 1 << v;
      degree[v]++; degree[w]++;
      choose(w + 1, Math.max(seen, w + 1), left - 1);
      degree[v]--; degree[w]--;
      adj[v] ^= 1 << w;
      adj[w] ^= 1 << v;
    }
  }
  choose(v + 1, known, (v === 0 ? 2 : 3) - degree[v]);
}
fill(0, 1);
console.log(JSON.stringify({n, triangle, orderTies, branches, solutions}));
