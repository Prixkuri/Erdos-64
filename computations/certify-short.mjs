// node certify-short.mjs [constraint JSON]. A no-dependency exhaustion of four
// sizes, using the smallest guaranteed intervals (directions are unrestricted).
import fs from 'node:fs';
const data=JSON.parse(fs.readFileSync(process.argv[2]??'tutte-short.json','utf8'));
const adj=Array.from({length:30},()=>[]);
function edge(a,b){adj[a].push(b);adj[b].push(a);}
for(let i=0;i<30;i++)edge(i,(i+1)%30);
for(let t=0;t<5;t++)for(const [a,b] of [[29,12],[28,7],[26,3]])edge((a+6*t)%30,(b+6*t)%30);
function checkCycle(c){
  if(c.length<3 || new Set(c).size!==c.length || c.some((v,i)=>!adj[v]?.includes(c[(i+1)%c.length])))throw Error("bad cycle");
}
const hi=[1,3,7,15], lo=[1,2,4,6],maxL=[],minU=[],bits=[];
for(let d=1;d<16;d++){
  bits[d]=[0,1,2,3].filter(t=>d&(1<<t));
  maxL[d]=lo[bits[d].at(-1)];minU[d]=hi[bits[d][0]];
}
const anchor=data.anchor;
checkCycle(anchor);
if(anchor.length!==8)throw Error('anchor');
const constraints=[[anchor,32,true]];
for(const c of data.cycles){
  checkCycle(c);
  for(const q of [4,8,16,32])if(q>=c.length)constraints.push([c,q,false]);
}
// Verify the orbit of the anchor by mapping distance signatures to one another.
const D=adj.map((_,s)=>{
  const dist=Array(30).fill(-1),queue=[s];dist[s]=0;
  for(const v of queue)for(const w of adj[v])if(dist[w]<0){dist[w]=dist[v]+1;queue.push(w);}
  return dist;
});
function signatures(c){return adj.map((_,v)=>c.map(w=>D[v][w]).join(','));}
const k0=signatures(anchor),octagons=[];
for(let s=0;s<30;s++){
  function walk(p){
    if(p.length===8){if(adj[s].includes(p[7])&&p[1]<p[7])octagons.push(p);return;}
    for(const w of adj[p.at(-1)])if(w>s&&!p.includes(w))walk([...p,w]);
  }
  walk([s]);
}
for(const c of octagons){
  let ok=false;
  for(const dir of [-1,1])for(let shift=0;shift<8;shift++){
    const labels=signatures(c.map((_,i)=>c[(shift+dir*i+8)%8])),map=k0.map(k=>labels.indexOf(k));
    if(!map.includes(-1)&&new Set(map).size===30&&adj.every((row,v)=>row.every(w=>adj[map[v]].includes(map[w]))))ok=true;
  }
  if(!ok)throw Error("octagon not in orbit");
}
const incident=adj.map((_,v)=>constraints.map(([c],i)=>c.includes(v)?i:-1).filter(i=>i>=0));
let nodes=0;
function search(domains,pending){
  nodes++;
  const queue=[...pending],queued=new Set(queue);
  for(let k=0;k<queue.length;k++){
    const id=queue[k],[c,q,shortOnly]=constraints[id];queued.delete(id);
    let upperLo=0,lowerHi=0;
    for(const v of c){upperLo+=maxL[domains[v]];lowerHi+=minU[domains[v]];}
    if(lowerHi>=q&&(shortOnly||upperLo<=q))return false;
    for(const v of c){
      const d=domains[v];let keep=0;
      for(const t of bits[d]){
        if(lowerHi-minU[d]+hi[t]<q || (!shortOnly && upperLo-maxL[d]+lo[t]>q))keep|=1<<t;
      }
      if(!keep)return false;
      if(keep!==d){
        upperLo+=maxL[keep]-maxL[d];lowerHi+=minU[keep]-minU[d];domains[v]=keep;
        for(const ci of incident[v])if(!queued.has(ci)){queued.add(ci);queue.push(ci);}
      }
    }
  }
  let branch=-1,score=-1;
  for(let v=0;v<30;v++)if(bits[domains[v]].length>1){
    const rank=incident[v].length/bits[domains[v]].length + (anchor.includes(v)?1000:0);
    if(rank>score){score=rank;branch=v;}
  }
  if(branch<0)return true;
  for(const t of bits[domains[branch]]){
    const next=domains.slice();next[branch]=1<<t;
    if(search(next,incident[branch]))return true;
  }
  return false;
}
if(search(Array(30).fill(15),constraints.keys()))throw Error("satisfying assignment found");
console.log({octagons:octagons.length,constraints:constraints.length,nodes,shortCase:"excluded"});
