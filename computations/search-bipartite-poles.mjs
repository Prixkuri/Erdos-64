// node search-bipartite-poles.mjs POINTS. Find a connected bipartite cubic
// three-pole without a dyadic cycle, on at most 2*POINTS-1 vertices. The three ports
// must all belong to the larger side by degree sums. The line side comprises
// triples of points. All two-powers up to the graph order are checked.
const m=Number(process.argv[2]);
if(!Number.isInteger(m)||m<4||m>64)throw Error("expected 4..64 points");
const adj=Array.from({length:2*m-1},()=>[]), used=new Uint8Array(2*m-1);
const cap=v=>v<3?2:3;
const max=Number(process.argv[3]??Math.pow(2,Math.floor(Math.log2(2*m-1))));
if(!Number.isInteger(max)||max<4||(max&(max-1)))throw Error("power-of-two cutoff required");
let nodes=0,blocks=0,witness=null;
function conflict(a,b){
  function walk(v,steps){
    if(v===b){const l=steps+2;return l>=4&&(l&(l-1))===0;}
    if(steps===max-2)return false;
    used[v]=1;
    for(const w of adj[v])if(!used[w]&&walk(w,steps+1)){used[v]=0;return true;}
    used[v]=0;return false;
  }
  return walk(a,0);
}
function search(p,known,prev=-1){
  if(witness)return;
  nodes++;
  if(p===known){
    if(blocks!==known-1)throw Error("invalid degree sum");
    const reached=new Set([0]);for(const v of reached)for(const w of adj[v])reached.add(w);
    if(reached.size===2*known-1)witness=adj.map(r=>[...r]);
    return;
  }
  if(p>=known)return;
  if(adj[p].length===cap(p)){search(p+1,known);return;}
  for(let q=p+1;q<=known&&q<m-1;q++){
    if(adj[q].length===cap(q)||conflict(p,q))continue;
    for(let r=q+1;r<=Math.max(known,q+1)&&r<m;r++){
      const key=q*m+r;
      if(key<=prev||adj[r].length===cap(r)||conflict(p,r)||conflict(q,r))continue;
      const line=m+blocks;blocks++;
      for(const x of [p,q,r]){adj[line].push(x);adj[x].push(line);}
      search(p,Math.max(known,r+1),key);
      for(const x of [p,q,r])adj[x].pop();
      adj[line].length=0;blocks--;
    }
  }
}
search(0,3);
console.log(JSON.stringify({pointCap:m,vertexCap:2*m-1,cutoff:max,nodes,witness}));
