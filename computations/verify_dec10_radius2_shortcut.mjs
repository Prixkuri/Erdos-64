// Nodes 0,...,k form a seed path in the completed graph. Its last edge is virtual.
import assert from "node:assert/strict";
const index = b => 31-Math.clz32(b);
function run(k,real=false){
 const s=k-1,t=k,g=Array(k+1).fill(0); let nodes=0,mx=0;
 const near=(a,b)=> (a===s&&b===t)||(a===t&&b===s);
 function insert(g,a,b){
   if(near(a,b)||(k===3 && ((a===0&&b>=s&&b<=t)||(b===0&&a>=s&&a<=t))))return false;
   if(g[a]&(1<<b))return true;
   function path(u,mask,n){
     if(u===b)return n===3||n===7;
     if(n===7)return false;
     let q=g[u]&~mask;
     while(q){const bit=q&-q;q^=bit;if(path(index(bit),mask|bit,n+1))return true;}
     return false;
   }
   if(path(a,1<<a,0))return false;
   g[a]|=1<<b;g[b]|=1<<a;return true;
 }
 function degree(x){let n=0;while(x){x&=x-1;++n;}return n;}
 for(let i=0;i<s;++i)assert(insert(g,i,i+1));
 if(real){g[s]|=1<<t;g[t]|=1<<s;}
 function prove(g){
   const n=g.length;assert(n<30&&++nodes<=2000000,"Incomplete: resource limit");mx=Math.max(mx,n);
   const metric=g.slice();metric[s]|=1<<t;metric[t]|=1<<s;
   let reached=metric[0]|1,nb=metric[0];
   while(nb){const bit=nb&-nb;nb^=bit;reached|=metric[index(bit)];}
   let best=null;
   function options(paths){
     const c=[];
     for(const p of paths){const h=g.slice();if(p.includes(n))h.push(0);
       let ok=true;
       for(let i=1;i<p.length&&ok;i++){let a=p[i-1],b=p[i];
         if(!near(a,b)) ok=insert(h,a,b);
       }
       if(ok){c.push(h);if(best!==null&&c.length>=best.length)return;}
     }
     best=c;
   }
   for(let u=1;u<n&&best?.length!==0;u++)if(!(reached&(1<<u))){
     const p=[[0,u]];for(let z=1;z<=n;z++)if(z!==u)p.push([0,z,u]);options(p);
   }
   for(let u=0;u<n&&best?.length!==0;u++)if(degree(g[u])<3-Number(u===s||u===t)){
     const p=[];for(let v=0;v<=n;v++)if(v!==u&&!near(u,v)&&!(g[u]&(1<<v)))p.push([u,v]);options(p);
   }
   if(best===null)throw Error("Witness "+JSON.stringify(g.map(x=>Array.from({length:n},(_,i)=>i).filter(i=>x&(1<<i)))));
   for(const h of best)prove(h);
 }
 prove(g);console.log({k,real,nodes,mx});
}
for(const arg of process.argv.slice(2)){
 const k=Math.abs(Number(arg));assert(k===1||k===2||k===3);run(k,Number(arg)<0);
}
