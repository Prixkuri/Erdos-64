// node three-poles.mjs ORDER. Enumerate connected graphs with three 2-valent
// ports (0,1,2), all other vertices cubic, rejecting power-of-two cycles.
const n=Number(process.argv[2]);
if(!Number.isInteger(n)||n<3||n>30)throw Error("order must lie in [3,30]");
const adj=Array.from({length:n},()=>[]), catalogue=new Map();
function pathLengths(s,t) {
  let mask=0;
  function walk(v,used,len){
    if(v===t){mask|=1<<len;return;}
    for(const w of adj[v])if(!(used & (1<<w)))walk(w,used|(1<<w),len+1);
  }
  walk(s,1<<s,0);return mask;
}
function record(){
  const reached=new Set([0]);
  for(const v of reached)for(const w of adj[v])reached.add(w);
  if(reached.size!==n)return;
  const spectra=[[0,1],[0,2],[1,2]].map(([s,t])=>pathLengths(s,t));
  const key=[...spectra].sort((a,b)=>a-b).join(',');
  if(!catalogue.has(key))catalogue.set(key,{spectra,adj:adj.map(row=>[...row])});
}
function vertex(v,known){
  if(v===n){record();return;}
  if(v>=known)return;
  function add(first,found,left){
    if(!left){vertex(v+1,found);return;}
    for(let w=first;w<=found&&w<=n-left;w++){
      if(adj[w].length===(w<3?2:3))continue;
      if(adj[w].length && (pathLengths(v,w)&((1<<3)|(1<<7)|(1<<15))))continue;
      adj[v].push(w);adj[w].push(v);
      add(w+1,Math.max(found,w+1),left-1);
      adj[w].pop();adj[v].pop();
    }
  }
  add(v+1,known,(v<3?2:3)-adj[v].length);
}
vertex(0,3);
console.log(JSON.stringify([...catalogue.values()]));
