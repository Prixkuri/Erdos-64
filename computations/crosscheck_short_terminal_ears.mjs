// Replay the open-ear search by testing paths directly in each extended graph.
import assert from "node:assert/strict";

function somePath(graph, source, target, accepts) {
  const seen = new Uint8Array(graph.length);
  function walk(vertex, length) {
    if (vertex === target) return accepts(length);
    seen[vertex] = 1;
    const found = graph[vertex].some(next => !seen[next] && walk(next, length + 1));
    seen[vertex] = 0;
    return found;
  }
  return walk(source, 0);
}

function addEar(graph, source, target, length) {
  const next = graph.map(neighbors => [...neighbors]);
  let tail = source;
  for (let step = 1; step <= length; step++) {
    const head = step === length ? target : next.length;
    if (head === next.length) next.push([]);
    next[tail].push(head);
    next[head].push(tail);
    tail = head;
  }
  return next;
}

function verify(maximum) {
  let states = 0;
  let leaves = 0;
  function visit(graph) {
    states++;
    let options;
    for (let v = 0; v < graph.length; v++) {
      if (graph[v].length >= (v < 2 ? 2 : 3)) continue;
      const choices = [];
      for (let w = 0; w < graph.length; w++) {
        if (v === w) continue;
        for (let d = 1; d <= maximum; d++) {
          if (d === 1 && graph[v].includes(w)) continue;
          if (somePath(graph, v, w, k => [4, 8, 16].includes(k + d))) continue;
          const next = addEar(graph, v, w, d);
          if (somePath(next, 0, 1, k => k > maximum)) break;
          choices.push(next);
        }
      }
      if (options === undefined || choices.length < options.length) options = choices;
      if (!options.length) break;
    }
    assert(options !== undefined, "found a network satisfying all degree bounds");
    if (!options.length) leaves++;
    for (const child of options) visit(child);
  }
  visit(addEar([[], []], 0, 1, maximum));
  return {maximum, states, leaves};
}

const limit = Number(process.argv[2] ?? 11);
// Optional lower endpoint for resuming an independent run.
const first = Number(process.argv[3] ?? 1);
assert(Number.isSafeInteger(first) && Number.isSafeInteger(limit) && first >= 1 && first <= limit);
for (let k = first; k <= limit; k++) console.log(verify(k));
