// Generate rooted four-port graphs by distributing four subdivisions over a cubic core.
// Optional JSON input is an array of lists of zero-based edges. Only undominated windows are printed.
import fs from 'node:fs';
const k4=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)k4.push([i,j]);
const k33=[];for(let i=0;i<3;i++)for(let j=3;j<6;j++)k33.push([i,j]);
const prism=k=>Array.from({length:k},(_,i)=>[[i,(i+1)%k],[i+k,(i+1)%k+k],[i,i+k]]).flat();
const petersen=Array.from({length:5},(_,i)=>[[i,(i+1)%5],[i+5,(i+2)%5+5],[i,i+5]]).flat();
const direct=Number(process.argv[2]);
const cores=direct?[]:process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2])):[[[0,1],[0,1],[0,1]],k4,k33,prism(3),prism(4),prism(5),petersen];
const best=[];
function record(adj,points){
  const masks=Array.from({length:4},()=>Array(4).fill(0));
  for(let i=0;i<4;i++){
   function paths(v,seen,l){
    const other=points.indexOf(v);
    if(other>=0&&i!==other)masks[i][other]|=1<<(l+1);
    for(const w of adj[v])if(!(seen>>w&1))paths(w,seen|(1<<w),l+1);
   }
   paths(points[i],1<<points[i],0);
  }
  for(let spare=0;spare<4;spare++)for(let x=0;x<4;x++)for(let y=0;y<4;y++){
   if(new Set([spare,x,y]).size<3)continue;
   const z=6-spare-x-y;
   const full=[masks[y][z],masks[x][z],masks[x][y]];
   const lo=full.map(u=>31-Math.clz32(u&-u)),hi=full.map(u=>31-Math.clz32(u));
   const dominates=(a,b,c,d)=>a.every((v,i)=>v>=c[i]&&b[i]<=d[i]);
   if(best.some(row=>dominates(row.lo,row.hi,lo,hi)))continue;
   for(let j=best.length-1;j>=0;j--)if(dominates(lo,hi,best[j].lo,best[j].hi))best.splice(j,1);
   best.push({lo,hi,masks:full,adj:adj.map(row=>row.slice()),ports:[points[x],points[y],points[z]],spare:points[spare]});
  }
}
for(const edges of cores){
 const n=1+Math.max(...edges.flat()),size=n+4,k=edges.length;
 if(size>=30)throw Error('bit mask size exceeded');
 function build(tally){
  const adj=Array.from({length:size},()=>[]),points=[];
  const add=(v,w)=>{if(v===w||adj[v].includes(w))return false;adj[v].push(w);adj[w].push(v);return true;};
  for(let i=0;i<k;i++){let [v,w]=edges[i];for(let j=0;j<tally[i];j++){const z=n+points.length;points.push(z);add(v,z);v=z;}if(!add(v,w))return;}
  for(let s=0;s<size;s++){
   function bad(v,seen,l){
    if(l>=4&&(l===4||l===8||l===16)&&adj[v].includes(s))return true;
    if(l===16)return false;
    for(const w of adj[v])if(w>s&&!(seen>>w&1)&&bad(w,seen|(1<<w),l+1))return true;
    return false;
   }
   if(bad(s,1<<s,1))return;
  }
  record(adj,points);
 }
 function choose(first,remaining,a){if(!remaining){build(a);return;}for(let i=first;i<k;i++){a[i]++;choose(i,remaining-1,a);a[i]--;}}
 choose(0,4,Array(k).fill(0));
}
if(direct)for(let n=4;n<=direct;n+=2){
 const adj=Array.from({length:n},()=>[]);
 function bad(s,t){
  function walk(v,mask,len){
   if(v===t)return len===3||len===7||len===15;
   if(len>=15)return false;
   for(const w of adj[v])if(!(mask>>w&1)&&walk(w,mask|1<<w,len+1))return true;
   return false;
  }
  return walk(s,1<<s,0);
 }
 function start(v,seen){
  if(v===n){const S=new Set([0]);for(const x of S)for(const w of adj[x])S.add(w);if(S.size===n)record(adj,[0,1,2,3]);return;}
  if(v>=seen)return;
  function add(first,found,left){
   if(!left){start(v+1,found);return;}
   for(let w=first;w<=found&&w<=n-left;w++){
    if(adj[w].length===(w<4?2:3)||adj[w].length&&bad(v,w))continue;
    adj[v].push(w);adj[w].push(v);add(w+1,Math.max(found,w+1),left-1);adj[v].pop();adj[w].pop();
   }
  }
  add(v+1,seen,(v<4?2:3)-adj[v].length);
 }
 start(0,4);console.error(n,best.length);if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(best));
}
console.log(JSON.stringify(best));
