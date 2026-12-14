// Independent enumeration. Real adjacency lists only. Roots are always 0 and 1.
// Positive argument: virtual root edge; negative argument: actual root edge.
import assert from "node:assert/strict";
function search(arg){
 const d=Math.abs(arg)-1,virtual=arg>0,c=d===0?0:d+1, n0=2+d;
 const seed=Array.from({length:n0},()=>[]),pair=(a,b)=>a+b===1&&a!==b;
 function edge(H,a,b){if(!H[a].includes(b)){H[a].push(b);H[b].push(a);}}
 if(!virtual)edge(seed,0,1);
 if(d>=1)edge(seed,0,2);
 if(d===2)edge(seed,2,3);
 function bad(H){
   for(let r=0;r<H.length;r++){
     function walk(v,depth,seen){
       if((depth===4||depth===8)&&H[v].includes(r))return true;
       if(depth===8)return false;
       for(const w of H[v])if(w>r&&!(seen&(1<<w))&&walk(w,depth+1,seen|(1<<w)))return true;
       return false;
     }
     if(walk(r,1,1<<r))return true;
   }
   return false;
 }
 function metricNeighbors(H,a){return virtual&&a<2?[...H[a],1-a]:H[a];}
 const stack=[seed];let visits=0,max=0;
 while(stack.length){
   const H=stack.pop(),n=H.length;assert(++visits<=2000000&&n<=30,"Incomplete");
   max=Math.max(max,n);
   const layer=metricNeighbors(H,c),within=new Set([c,...layer]);
   for(const x of layer)for(const y of metricNeighbors(H,x))within.add(y);
   let best=null;
   function take(routes){
     const options=[];
     for(const route of routes){
       const J=H.map(row=>row.slice());if(route.includes(n))J.push([]);
       for(let i=1;i<route.length;i++){
         const a=route[i-1],b=route[i];if(!virtual||!pair(a,b))edge(J,a,b);
       }
       if(d===2&&(J[c].includes(0)||J[c].includes(1)))continue;
       if(!bad(J)){options.push(J);if(best!==null&&options.length>=best.length)return;}
     }
     best=options;
   }
   for(let a=n-1;a>=0&&best?.length!==0;a--)if(!within.has(a)){
     const routes=[[a,c]];for(let m=0;m<=n;m++)if(m!==a&&m!==c)routes.push([a,m,c]);take(routes);
   }
   for(let i=0;i<n&&best?.length!==0;i++){
     const a=d===0?i:n-1-i;
     if(H[a].length<(a<2?2:3)){
       const routes=[];for(let m=0;m<=n;m++)if(m!==a&&!H[a].includes(m)&&!(virtual&&pair(a,m)))routes.push([a,m]);
       take(routes);
     }
   }
   assert(best!==null,"Witness "+JSON.stringify(H));for(const h of best)stack.push(h);
 }
 console.log({arg,visits,max});
}
for(const arg of process.argv.slice(2).map(Number)){assert([1,2,3].includes(Math.abs(arg)));search(arg);}
