// Four-edge interfaces, cubic tree cells, and forbidden cycle lengths 4, 8, 16, 32.
// Every port leaf represents the midpoint of its interface edge (a half edge).
const forms = [[]];
const largestForbidden=Number(process.argv[3]??16);
if (![8,16,32].includes(largestForbidden)) throw Error('Use 8, 16, or 32');
const cactusFive=process.argv[4]?.startsWith('cactus-five');
const forbidden=(cactusFive ? [2,3,4,8,16,32] : [2,4,8,16,32]).filter(t=>t<=largestForbidden);
for (let a = 0; a < 4; a++) {
  for (let b = a + 1; b < 4; b++) forms.push([[a, b]]);
}
forms.push([[0, 1], [2, 3]], [[0, 2], [1, 3]], [[0, 3], [1, 2]]);
function key(pairs) {
  return pairs.map(([a,b]) => a<b ? `${a}${b}` : `${b}${a}`).sort().join('/');
}
const formIndex = new Map(forms.map((form,i) => [key(form),i]));
function permutations(values) {
  if (!values.length) return [[]];
  return values.flatMap(v => permutations(values.filter(w => w!==v)).map(p => [v,...p]));
}
const relabelings = Array.from({length:5},(_,width)=>permutations([0,1,2,3])
  .filter(p=>p.slice(0,width).every(v=>v<width))
  .map(p=>forms.map(form=>formIndex.get(key(form.map(([a,b])=>[p[a],p[b]]))))));

// A terminal subset in a tree determines every edge by parity on either shore.
function localRouting(graph, terminals, roots, cycles, choice) {
  const used = graph.map(() => []);
  let halfLength = 0;
  function visit(v,parent) {
    let parity = v < 8 ? Number(terminals.has(v)) : 0;
    for (const w of graph[v]) if (w!==parent) {
      const child = visit(w,v);
      if (child) {
        used[v].push(w); used[w].push(v);
        halfLength += v<8 && w<8 ? 0 : v<8 || w<8 ? 1 : 2;
      }
      parity ^= child;
    }
    return parity;
  }
  for (const root of roots) if (visit(root,-1)) return undefined;
  for (let i=0;i<cycles.length;i++) {
    const cycle=cycles[i];
    if (choice & (1<<i)) for (let j=0;j<cycle.length;j++) {
      const a=cycle[j], b=cycle[(j+1)%cycle.length];
      if (used[a].includes(b)) {
        used[a]=used[a].filter(v=>v!==b); used[b]=used[b].filter(v=>v!==a); halfLength-=2;
      } else {
        used[a].push(b); used[b].push(a); halfLength+=2;
      }
    }
    if (cycle.every((a,j)=>used[a].includes(cycle[(j+1)%cycle.length]))) return undefined;
  }
  if (halfLength%2) throw Error('Invalid terminal parity');
  if (used.some(row=>row.length>2)) return undefined;
  const pairs = [];
  for (const v of terminals) {
    let prev = v, w = used[v][0];
    while (w>=8) {
      const next = used[w].find(x => x!==prev);
      prev = w; w = next;
    }
    if (v<w) pairs.push([v,w]);
  }
  return {pairs,length:halfLength/2};
}
function transfer(graph,roots,leftWidth,rightWidth,cycles=[]) {
  const result = {reject:new Int32Array(10),extend:[],rightWidth};
  const rightSets = [[], ...forms.slice(1,7).map(form => form.flat().map(v=>v+4)), [4,5,6,7]];
  for (let i=0; i<forms.length; i++) for (const right of rightSets) for (let choice=0;choice<(1<<cycles.length);choice++) {
    const old = forms[i];
    if (old.flat().some(v=>v>=leftWidth) || right.some(v=>v>=4+rightWidth)) continue;
    const terminals = new Set([...old.flat(),...right]);
    const local = localRouting(graph,terminals,roots,cycles,choice);
    if (!local) continue;
    const pairs = [...old,...local.pairs];
    const adj = Array.from({length:8},()=>[]);
    for (const [a,b] of pairs) { adj[a].push(b); adj[b].push(a); }
    const seen = new Set();
    const output = [];
    let closed = 0;
    for (const v of terminals) if (!seen.has(v)) {
      const todo=[v], ends=[];
      seen.add(v);
      while (todo.length) {
        const w=todo.pop();
        if (w>=4) ends.push(w-4);
        for (const x of adj[w]) if (!seen.has(x)) {seen.add(x); todo.push(x);}
      }
      if (ends.length===0) closed++;
      else if (ends.length===2) output.push(ends);
      else throw Error('Invalid joined linkage');
    }
    if (!right.length && closed===1) {
      const mask = forbidden.filter(t => t>=local.length && t-local.length<32)
        .reduce((m,t) => m | (1 << (t-local.length)),0);
      result.reject[i] |= mask;
    } else if (!closed && right.length) {
      result.extend.push([i,formIndex.get(key(output)),local.length]);
    }
  }
  return result;
}
const treeTypes=new Set(), byLeft=Array.from({length:5},()=>[]),forestReps=[];
let labeled=0;
function register(edges,parts) {
  labeled++;
  recordTopology(edges,parts);
}
function recordTopology(edges,parts) {
  const graph=Array.from({length:14},()=>[]);
  for (const [a,b] of edges) {graph[a].push(b); graph[b].push(a);}
  // Only right labels are interchangeable; components may be rooted at any leaf.
  function signature(v,parent) {
    if (v<8) return v<4 ? String(v) : 'R';
    return '('+graph[v].filter(w=>w!==parent).map(w=>signature(w,v)).sort().join('')+')';
  }
  const sig=parts.map(part => part.map(v=>(v<4 ? String(v) : 'R')+':'+signature(graph[v][0],v)).sort()[0]).sort().join('|');
  if (treeTypes.has(sig)) return;
  treeTypes.add(sig);
  const leaves=parts.flat(), left=leaves.filter(v=>v<4).length, right=leaves.length-left;
  if (process.argv[6]!=='singletons' || graph.slice(8).filter(row=>row.length).length===1) {
    byLeft[left].push(transfer(graph,parts.map(part=>part[0]),left,right));
  }
  if (pseudo) forestReps.push({edges,parts});
  if (process.argv[5]==='general') {
    for (const [a,b] of edges) if (a>=8 && b>=8) {
      const merged=edges.filter(([u,v])=>u!==a || v!==b)
        .map(row=>row.map(v=>v===b ? a : v));
      recordTopology(merged,parts);
    }
  }
}
function grow(leaves,firstBranch,step,edges,done) {
  if (step===leaves.length) {done(edges);return;}
  const branch=firstBranch+step-2;
  for (let i=0; i<edges.length; i++) {
    const [a,b]=edges[i];
    const next=edges.slice();
    next.splice(i,1,[a,branch],[b,branch],[leaves[step],branch]);
    grow(leaves,firstBranch,step+1,next,done);
  }
}
function trees(leaves,firstBranch,done) {
  grow(leaves,firstBranch,3,leaves.slice(0,3).map(v=>[v,firstBranch]),done);
}
const mode=process.argv[4]??'forests';
if (!['trees','forests','wires','varying','pseudoforest','pseudo-one','pseudo-wires','pseudo-varying','cactus-five','cactus-five-varying'].includes(mode)) throw Error('Unknown cell class');
const pseudo=mode.startsWith('pseudo') || cactusFive;
if (pseudo && process.argv[5]==='general') throw Error('Pseudoforest mode uses cubic cells');
const widths=mode.endsWith('varying') ? [1,2,3,4] : [4];
for (const l of widths) for (const r of widths) {
  const ports=[0,1,2,3,4,5,6,7].filter(v=>v<4 ? v<l : v<4+r);
  function cells(wires) {
    const rest=ports.filter(v=>!wires.some(pair=>pair.includes(v)));
    if (rest.length<3) return;
    trees(rest,8,edges=>register([...wires,...edges],[...wires,rest]));
    if (mode==='trees') return;
    for (let mask=1; mask<1<<rest.length; mask+=2) {
      const first=rest.filter((_,i)=>mask & (1 << i));
      const second=rest.filter((_,i)=>!(mask & (1 << i)));
      if (Math.min(first.length,second.length)<3) continue;
      trees(first,8,a=>trees(second,8+first.length-2,b=>register([...wires,...a,...b],[...wires,first,second])));
    }
  }
  cells([]);
  if (mode.endsWith('wires') || mode.endsWith('varying') || mode==='pseudo-one') for (let a=0;a<l;a++) for (let x=4;x<4+r;x++) {
    cells([[a,x]]);
    if (mode==='pseudo-one') continue;
    for (let b=a+1;b<l;b++) for (let y=4;y<4+r;y++) if (x!==y) cells([[a,x],[b,y]]);
  }
}
const expected={trees:10395,forests:11550,wires:13606};
if (mode in expected && labeled!==expected[mode]) throw Error('Incomplete enumeration');
if (pseudo) {
  // Opening one edge of the sole cycle of a cubic cell and suppressing its
  // two ends gives a tree. Reverse this step at two distinct tree edges.
  for (const {edges,parts} of forestReps) {
    const choices=parts.map((part,index)=>{
      const vertices=new Set([part[0]]);
      for (let i=0;i<edges.length;i++) for (const [u,v] of edges) if (vertices.has(u)||vertices.has(v)) {
        vertices.add(u); vertices.add(v);
      }
      const inner=edges.filter(([u])=>vertices.has(u));
      const a=14+2*index,b=a+1, candidates=[];
      for (let i=-1;i<inner.length;i++) for (let j=i+1;j<inner.length;j++) {
        if (i===-1 && j!==0) continue;
        let tree=inner;
        if (i>=0) {
          const [u,v]=inner[i], [x,y]=inner[j];
          tree=[...inner.filter((_,t)=>t!==i && t!==j),[u,a],[v,a],[x,b],[y,b]];
        }
        const graph=Array.from({length:14+2*parts.length},()=>[]);
        for(const [u,v] of tree){graph[u].push(v);graph[v].push(u);}
        function signature(v,p) {
          if (v<8) return v<4 ? String(v) : 'R';
          return '('+graph[v].filter(x=>x!==p).map(x=>signature(x,v)).sort().join('')+')';
        }
        if (i===-1) {
          const sig=part.map(v=>(v<4?String(v):'R')+':'+signature(graph[v][0],v)).sort()[0];
          candidates.push({tree,sig}); continue;
        }
        function findPath(v,p) {
          if(v===b)return [v];
          for(const w of graph[v]) if(w!==p){const tail=findPath(w,v);if(tail)return [v,...tail];}
        }
        const cycle=findPath(a,-1);
        if (forbidden.includes(cycle.length)) continue;
        // In the closed graph each cycle vertex has one hanging rooted tree.
        const arms=cycle.map(v=>signature(graph[v].find(w=>!cycle.includes(w)),v));
        const words=[];
        for (const seq of [arms,[...arms].reverse()]) for(let m=0;m<seq.length;m++) {
          words.push([...seq.slice(m),...seq.slice(0,m)].join('/'));
        }
        candidates.push({tree,sig:'C'+words.sort()[0],cycle});
      }
      return candidates;
    });
    function combine(selected) {
      if(selected.length<choices.length){for (const c of choices[selected.length])combine([...selected,c]);return;}
      const sig=selected.map(c=>c.sig).sort().join('|');
      if(treeTypes.has(sig)) return;
      treeTypes.add(sig);
      const graph=Array.from({length:14+2*parts.length},()=>[]);
      for(const c of selected)for(const [u,v] of c.tree){graph[u].push(v);graph[v].push(u);}
      const leaves=parts.flat(),l=leaves.filter(v=>v<4).length,r=leaves.length-l;
      byLeft[l].push(transfer(graph,parts.map(p=>p[0]),l,r,selected.flatMap(c=>c.cycle?[c.cycle]:[])));
    }
    combine([]);
  }
}
if (cactusFive) {
  // Two pentagons linked at their respective vertex 0 consume all eight stubs.
  const body=[9,10,11,12,14,15,16,17], seen=new Set();
  for (const portOrder of permutations(body)) {
    const left=portOrder.slice(0,4);
    // Reflection fixing the bridge in either pentagon, and swapping the rings.
    const orbit=[];
    for (const swap of [false,true]) for (const flipA of [false,true]) for (const flipB of [false,true]) {
      orbit.push(left.map(v=>{
        const ring=v>=13, pos=v-(ring?13:8);
        return (ring!==swap?13:8) + ((ring?flipB:flipA)?5-pos:pos);
      }).join(','));
    }
    const sig=orbit.sort()[0];
    if (seen.has(sig)) continue;
    seen.add(sig);
    const rings=[[8,9,10,11,12],[13,14,15,16,17]];
    const edges=[[8,13],...portOrder.map((v,i)=>[i,v])];
    for (const ring of rings) for (let i=1;i<5;i++) edges.push([ring[i-1],ring[i]]);
    const graph=Array.from({length:18},()=>[]);
    for (const [a,b] of edges) {graph[a].push(b);graph[b].push(a);}
    byLeft[4].push(transfer(graph,[0],4,4,rings));
  }
  console.log('double pentagon types',seen.size);
}
console.log({labeled,types:byLeft.reduce((count,arr)=>count+arr.length,0)});
// Cells with the same rejection mask at a slot can be discarded together.
function catalog(plans,slot) {
  if (slot===10) return {plans};
  const groups=new Map();
  for (const plan of plans) {
    const mask=plan.reject[slot];
    if (!groups.has(mask)) groups.set(mask,[]);
    groups.get(mask).push(plan);
  }
  return {slot,groups:[...groups].map(([mask,group])=>[mask,catalog(group,slot+1)])};
}
const catalogs=byLeft.map(plans=>catalog(plans,1));
function canon(masks,width) {
  let best;
  for (const p of relabelings[width]) {
    const next=p.map(i=>masks[i]>>>0);
    if (!best || earlier(next,best)) best=next;
  }
  return best;
}
function earlier(a,b) {
  for (let i=1;i<a.length;i++) if (a[i]!==b[i]) return a[i]<b[i];
  return false;
}
let states=widths.map(width=>[width,[1,0,0,0,0,0,0,0,0,0]]);
const limit=Number(process.argv[2]??10);
for (let step=1;step<=limit && states.length;step++) {
  const next=Array.from({length:5},()=>new Map());
  for (const [width,state] of states) {
    function visit(node) {
      if (node.groups) {
        for (const [mask,child] of node.groups) if (!(mask & state[node.slot])) visit(child);
        return;
      }
      for (const tr of node.plans) {
        const out=[1,0,0,0,0,0,0,0,0,0];
        for (const [i,j,shift] of tr.extend) out[j] |= (state[i]<<shift) & ((cactusFive || mode==='pseudo-one') && largestForbidden===16 ? 0xffff : -1);
        const normal=canon(out,tr.rightWidth); next[tr.rightWidth].set(normal.join(','),normal);
      }
    }
    visit(catalogs[width]);
  }
  const fixed = mode==='pseudo-one' && next.reduce((n,map)=>n+map.size,0)===states.length
    && states.every(([width,state])=>next[width].has(state.join(',')));
  states=next.flatMap((map,width)=>[...map.values()].map(s=>[width,s]));
  console.log('cells',step,'states',states.length);
  if (fixed) { console.log('nonempty fixed point at depths',step-1,step); break; }
}
