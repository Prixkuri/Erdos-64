// Independent finite calculation on the 90 shortest cycles of the Tutte-Coxeter graph.
const n=30,edges=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
for(let t=0;t<5;t++)for(const [u,v] of [[29,12],[28,7],[26,3]])
  edges.push([(u+6*t)%n,(v+6*t)%n]);
const adj=Array.from({length:n},()=>[]);
edges.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
const cycles=[];
for(let s=0;s<n;s++){
  const used=new Set([s]),es=[];
  function walk(v,first){
    for(const [w,e] of adj[v]){
      if(w===s && es.length===7 && first<v)cycles.push([...es,e]);
      if(w<=s||used.has(w)||es.length===7)continue;
      used.add(w);es.push(e);walk(w,es.length===1?w:first);es.pop();used.delete(w);
    }
  }
  walk(s,-1);
}
if(cycles.length!==90)throw Error("short-cycle count");
const masks=cycles.map(c=>c.reduce((mask,e)=>e>=29?mask^(1<<(e-29)):mask,0));
const visit=adj.map(row=>cycles.map(c=>row.filter(([,e])=>c.includes(e)).length===2));
for(let v=0;v<n;v++)for(const [,e] of adj[v])
  if(cycles.filter((c,i)=>visit[v][i]&&!c.includes(e)).length!==8)throw Error("turn incidence");
const p=1000003; // Products below 1.1e12; exact in JavaScript binary64.
function mod(x){return ((x%p)+p)%p;}
function inv(x){let a=x,b=p-2,z=1;while(b){if(b%2)z=mod(z*a);a=mod(a*a);b>>=1;}return z;}
const rows=edges.map((_,e)=>cycles.map(c=>Number(c.includes(e))));
const pivots=[];
for(let col=0;col<90&&pivots.length<rows.length;col++){
  const pivot=pivots.length,k=rows.findIndex((row,i)=>i>=pivot&&row[col]!==0);
  if(k<0)continue;
  [rows[k],rows[pivot]]=[rows[pivot],rows[k]];
  const base=rows[pivot],scale=inv(base[col]);
  for(let j=col;j<90;j++)base[j]=mod(base[j]*scale);
  for(let i=0;i<rows.length;i++)if(i!==pivot){
    const factor=rows[i][col];for(let j=col;j<90;j++)rows[i][j]=mod(rows[i][j]-factor*base[j]);
  }
  pivots.push(col);
}
let seed=17;
function dual(){
  const h=Array(90).fill(0);
  for(let j=0;j<90;j++)if(!pivots.includes(j)){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;h[j]=seed%p;
  }
  pivots.forEach((c,i)=>h[c]=mod(-rows[i].reduce((s,x,j)=>s+x*h[j],0)));
  for(let e=0;e<45;e++)if(mod(cycles.reduce((s,C,i)=>s+(C.includes(e)?h[i]:0),0))!==0)throw Error("dual row");
  return h;
}
const H=[dual(),dual()];
const key=(a,b)=>a*p+b;
const sums=[[[0,0]],H[0].map((x,i)=>[x,H[1][i]]),[]];
for(let i=0;i<90;i++)for(let j=0;j<=i;j++)sums[2].push(
  [mod(H[0][i]+H[0][j]),mod(H[1][i]+H[1][j])]);
const lookup=sums.map(row=>new Set(row.map(([a,b])=>key(a,b))));
const parity=new Uint8Array(1<<16);
for(let i=1;i<parity.length;i++)parity[i]=1^parity[i&(i-1)];
const hist={},survive={};
for(let sig=0;sig<parity.length;sig++){
  const lo=masks.map(m=>34-parity[sig&m]),even=lo.filter(x=>x===34).length;
  hist[even]=(hist[even]??0)+1;
  const extras=(3008-90*33-even)/2;
  if(extras>=0&&!Number.isInteger(extras))throw Error("nonintegral residual");
  if(extras<0||extras>4)continue;
  const target=H.map(h=>mod(-mod(h.reduce((s,x,i)=>s+x*lo[i],0))*inv(2)));
  const a=extras>>1,b=extras-a;
  if(sums[a].some(([x,y])=>lookup[b].has(key(mod(target[0]-x),mod(target[1]-y)))))
    survive[even]=(survive[even]??0)+1;
}
const singleEven=visit.map(row=>{
  let min=90;
  for(let sig=0;sig<parity.length;sig++){
    let even=0;
    for(let i=0;i<90;i++)even+=Number(parity[sig&masks[i]]===Number(row[i]));
    min=Math.min(min,even);
  }
  return min;
});
console.log({cycles:cycles.length,rank:pivots.length,hist,survive,singleEven});
if(Math.min(...Object.keys(hist).map(Number))<30||Object.keys(survive).length)
  throw Error("failed order-370 certificate");
if(Math.min(...singleEven)<=14)throw Error("single-vertex parity obstruction failed");
