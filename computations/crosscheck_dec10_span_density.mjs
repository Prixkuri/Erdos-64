// Directly test all eight-letter words; an edge suffix with mean >2/3 would violate the result.
import assert from "node:assert/strict";
const q=8;
function verify(d,r) {
 const n=2*d+r, base=Array(n).fill(0);
 const add=(g,a,b)=>{g[a]|=1<<b;g[b]|=1<<a;};
 for(const s of [0,d,n-d])for(let k=0;k<7;k++)add(base,(s+k)%n,(s+k+1)%n);
 let E=[],V=new Set();
 for(let w=0;w<3**q;w++){
  const g=[...base],m=Array(n).fill(-1),out=Array(n).fill(-1);
  let k=w,ok=true;
  for(let t=0;t<q;t++,k=Math.floor(k/3)) {
   const c=k%3,v=t%n;
   if(out[v]>=0&&out[v]!==c){ok=false;break;}out[v]=c;
   if(c===0)continue;
   if(c===2&&r===0){ok=false;break;}
   const z=(v+(c===1?d:n-d))%n;
   if((m[v]>=0&&m[v]!==z)||(m[z]>=0&&m[z]!==v)){ok=false;break;}
   m[v]=z;m[z]=v;add(g,v,z);
  }
  if(!ok||out.some((c,v)=>c===0&&m[v]>=0))continue;
  function cycle(s,v,seen,depth) {
   if((depth===4||depth===8||depth===16)&&(g[v]&(1<<s)))return true;
   if(depth===16)return false;
   let a=g[v]&~seen&~((1<<(s+1))-1);
   while(a){const l=a&-a;a-=l; const z=31-Math.clz32(l);if(cycle(s,z,seen|l,depth+1))return true;}
   return false;
  }
  if(g.some((_,s)=>cycle(s,s,1<<s,1)))continue;
  const a=w%(3**7),b=Math.floor(w/3),gain=Math.floor(w/3**7)?1:-2;
  E.push([a,b,gain]);V.add(a);V.add(b);
 }
 const h=Array(3**7).fill(0);
 for(let t=0;t<V.size;t++){
  const nxt=[...h];
  for(const [a,b,gain] of E)nxt[b]=Math.max(nxt[b],h[a]+gain);
  if(nxt.every((val,i)=>val===h[i]))break;
  h.splice(0,h.length,...nxt);
 }
 assert(E.every(([a,b,gain])=>h[b]>=h[a]+gain),[d,r]);
 return [E.length,Math.max(...h)];
}
let edges=0,pot=0;
for(let d=2;d<=9;d++)for(let r=0;r<=9;r++){
 const [e,p]=verify(d,r);edges+=e;pot=Math.max(pot,p);
}
console.log({cases:80,edges,pot});

const n=40,m=x=>(n+(x%2?8:-2)-x+n)%n,T=x=>(x+1)%n,B=x=>m(T(m(x)));
assert(Array.from({length:n},(_,x)=>B(x)===(21*x+9)%n).every(Boolean));
const cnt={4:0,8:0};
function test(path){
 const x=path.at(-1);
 for(const z of [m(x),T(x),(x+n-1)%n]){
  if(z===path[0]&&[4,8].includes(path.length)&&path[1]<x)cnt[path.length]++;
  if(z>path[0]&&!path.includes(z)&&path.length<8)test([...path,z]);
 }
}
for(let i=0;i<n;i++)test([i]);assert.deepEqual(cnt,{4:0,8:0});console.log('40-vertex example',cnt);
