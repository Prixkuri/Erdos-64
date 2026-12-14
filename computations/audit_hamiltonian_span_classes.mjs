// Independent replay using different window sizes and a compressed vertex index.
// Testing a new chord uses two disjoint paths meeting at the midpoint of a cycle.
import assert from 'node:assert/strict';

function survives(a, b, c, width) {
  const e = a + b, n = 2 * e + c, m = Math.min(width, n);
  const shifts = new Set([a, -a, e, -e].map(x => (x + n) % n));
  const ids = new Map(), row = [];
  function idx(x) {
    if (!ids.has(x)) { ids.set(x, ids.size); row.push(new Set()); }
    return ids.get(x);
  }
  for (const s of new Set([0, ...shifts])) {
    for (let i = 0; i < m; ++i) {
      const x = idx((s+i)%n);
      if (i === 0) continue;
      const y = idx((s+i-1)%n); row[x].add(y); row[y].add(x);
    }
  }
  if (m === n && [4,8,16,32].includes(n)) return false;
  const base = row.map(x => [...x]);
  const centers = Array.from({length:m}, (_,i) => ids.get(i));
  const possible = centers.map((_,i) => [...shifts].map(s => idx((i+s)%n)));
  const partner = new Int16Array(row.length).fill(-1);
  const seen = new Uint8Array(row.length);
  function visitNeighbors(x, fn) {
    for (const y of base[x]) if (fn(y)) return true;
    return partner[x] >= 0 && fn(partner[x]);
  }
  function violates(u, v) {
    // Distances from v also rule out paths in different components and prune
    // searches where the two arms cannot reach each other in the remaining steps.
    const dist = new Int16Array(row.length).fill(100);
    let queue = [v]; dist[v]=0;
    for (let i=0; i<queue.length; ++i) {
      const x=queue[i];
      visitNeighbors(x, y => { if (dist[y] === 100) {dist[y]=dist[x]+1;queue.push(y);} });
    }
    for (const size of [4,8,16,32]) {
      if (dist[u] > size-1) continue;
      if (dist[u] === size-1) return true;
      // Both arms are simple. Their only common point must be their meeting point.
      function reach(x, middle, left) {
        if (x === middle) return left === 0;
        if (left === 0 || seen[x]) return false;
        seen[x]=1;
        const ok=visitNeighbors(x, y=>reach(y,middle,left-1));
        seen[x]=0; return ok;
      }
      function arm(x, left) {
        if (x===v || seen[x] || dist[x]>left+size/2-1) return false;
        if (left===0) return reach(v,x,size/2-1);
        seen[x]=1;
        const ok=visitNeighbors(x, y=>arm(y,left-1));
        seen[x]=0; return ok;
      }
      if (arm(u,size/2)) return true;
    }
    return false;
  }
  function complete() {
    // Pick the last most constrained central vertex, independently of label order.
    let x=-1, options;
    for (let i=m-1; i>=0; --i) {
      const u=centers[i]; if (partner[u]>=0) continue;
      const neighbors=possible[i].filter(v=>partner[v]<0);
      if (neighbors.length===0) return false;
      if (x<0||neighbors.length<options.length) {x=u; options=neighbors;}
    }
    if (x<0) return true;
    for (const y of options) {
      if (violates(x,y)) continue;
      partner[x]=y;partner[y]=x;
      if (complete()) return true;
      partner[x]=-1;partner[y]=-1;
    }
    return false;
  }
  return complete();
}

function limits(m) { return [m,m,2*Math.ceil(m/2)]; }
let cells=null, previous=null;
const stages=process.argv.length>2?process.argv.slice(2).map(Number):[13,19,28];
for (const m of stages) {
  const cap=limits(m), todo=[];
  for(const start of cells??[[2,0,0]]) {
    const end=cap.map((limit,j)=>!previous || start[j]===previous[j]?limit:start[j]);
    for(let a=start[0];a<=end[0];a++)
      for(let b=start[1];b<=end[1];b++)
        for(let c=start[2];c<=end[2];c+=2) todo.push([a,b,c]);
  }
  cells=todo.filter(([a,b,c])=>survives(a,b,c,m));
  previous=cap;
  console.log(JSON.stringify({m,cases:todo.length,survivors:cells.length}));
}
if(cells.length) console.log(JSON.stringify(cells));
assert.equal(cells.length,0);
