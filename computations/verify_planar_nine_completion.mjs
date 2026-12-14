// Complete a subdivided K4, optionally adding parallel three-edge paths
// across each of its three inner faces. Every vertex must reach degree 3.
const directions = process.argv.slice(2).map(Number);
if (directions.length !== 0 && (directions.length !== 3 ||
    !directions.every(d => Number.isInteger(d) && d >= 0 && d < 3))) {
  throw Error("usage: node verify_planar_nine_completion.mjs [DIR0 DIR1 DIR2]");
}

function complete(faceChoices) {
  const graph = Array.from({length: 13}, () => []);
  function join(a, b) { graph[a].push(b); graph[b].push(a); }
  function undo(a, b) {
    if (graph[a].pop() !== b || graph[b].pop() !== a) throw Error("undo order");
  }
  const poles = [];
  for (let i = 0; i < 3; i++) {
    const face = [0, 1 + i, 4 + 3*i, 5 + 3*i, 6 + 3*i, 1 + (i+1)%3];
    join(0, 1+i);
    for (let j = 1; j < 5; j++) join(face[j], face[j+1]);
    const d = faceChoices[i];
    poles.push([face[d], face[d+3]]);
  }
  const counts = [0, 0, 0];
  let nodes = 0;

  function endpoints(start, firstLength, lastLength) {
    const found = new Uint8Array(graph.length);
    const seen = new Uint8Array(graph.length);
    function walk(v, depth) {
      if (depth === firstLength || depth === lastLength) found[v] = 1;
      if (depth === lastLength) return;
      seen[v] = 1;
      for (const w of graph[v]) if (!seen[w]) walk(w, depth+1);
      seen[v] = 0;
    }
    walk(start, 0);
    return found;
  }
  function addArm(i) {
    const [u,v] = poles[i];
    const a = graph.length;
    graph.push([], []);
    join(u,a); join(a,a+1); join(a+1,v);
    counts[i]++;
  }
  function removeArm(i) {
    const [u,v] = poles[i];
    const a = graph.length-2;
    undo(a+1,v); undo(a,a+1); undo(u,a);
    graph.pop(); graph.pop();
    counts[i]--;
  }
  function search() {
    nodes++;
    const deficient = [];
    for (let v = 0; v < graph.length; v++) {
      if (graph[v].length < 3) deficient.push(v);
    }
    if (!deficient.length) return {counts: [...counts], graph: graph.map(n => [...n])};

    // Find all possible neighbours of a deficient vertex. A not-yet-seen
    // vertex must belong to one of the three types of new arm.
    const canAdd = poles.map(([u,v],i) => counts[i] < 18 && !endpoints(u,1,5)[v]);
    function moves(v) {
      const blocked = endpoints(v,3,7);
      const options = [];
      for (let w = 0; w < graph.length; w++) {
        if (v !== w && !graph[v].includes(w) && !blocked[w]) options.push([-1,w]);
      }
      for (let i = 0; i < 3; i++) {
        if (!canAdd[i]) continue;
        if (poles[i].includes(v)) {
          options.push([i,-1]); // The arm itself raises v's degree.
        } else {
          const a = graph.length;
          addArm(i);
          const excluded = endpoints(v,3,7);
          for (const w of [a,a+1]) if (!excluded[w]) options.push([i,w]);
          removeArm(i);
        }
      }
      return options;
    }
    let v, options;
    for (const x of deficient) {
      const choices = moves(x);
      if (!choices.length) return;
      if (!options || choices.length < options.length) {
        v = x;
        options = choices;
      }
    }
    for (const [i,w] of options) {
      if (i >= 0) addArm(i);
      if (w >= 0) join(v,w);
      const result = search();
      if (result) return result;
      if (w >= 0) undo(v,w);
      if (i >= 0) removeArm(i);
    }
  }
  const result = search();
  return {faceChoices, nodes, result: result ?? null};
}

if (directions.length) {
  console.log(JSON.stringify(complete(directions)));
} else {
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) for (let c = 0; c < 3; c++) {
    console.log(JSON.stringify(complete([a,b,c])));
  }
}
