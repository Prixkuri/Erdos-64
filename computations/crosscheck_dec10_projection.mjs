// Independently build the action words U=M T^-1 M T M T M and fold locally.
import assert from "node:assert/strict";

const width = Number(process.argv[2] ?? 4);
const lengths = (process.argv[3] ?? "4,8,16").split(",").map(Number);
const E=[]; let next=1;
function extend(v,op) {
  const w=next++; E.push(op==="-"?[w,1,v]:[v,op==="m"?0:1,w]); return w;
}
const y=[0], z=[];
for(let i=0;i<width;i++) y.push(extend(y[i],"+"));
for(let i=0;i<=width;i++) {
  let v=y[i]; for(const letter of "m+m+m-m")v=extend(v,letter);
  z.push(v);
}
for(let i=0;i<width;i++) E.push([z[i],1,z[i+1]]);
function normalize(list) {
  // Merge equal sources' targets until both partial operations and their inverses are single-valued.
  for(;;) {
    const out=new Map(); let merge=null;
    for(const [a,f,b] of list){
      if(a===b)return null;
      for(const [x,k,v] of [[a,f,b],[b,-f,a]]){
        const key=x+","+k;
        if(out.has(key)&&out.get(key)!==v){merge=[out.get(key),v];break;}
        out.set(key,v);
      }
      if(merge)break;
    }
    if(!merge){
      for(const [a,f,b] of list)if(f===1 && (out.get(b+",1")===a || out.get(a+",0")===b))return null;
      const g=new Map();
      for(const [a,,b] of list){if(!g.has(a))g.set(a,new Set());if(!g.has(b))g.set(b,new Set());g.get(a).add(b);g.get(b).add(a);}
      return g;
    }
    const [a,b]=merge;
    list=list.map(([x,k,v])=>[x===b?a:x,k,v===b?a:v]);
  }
}
function cycle(g,lim){
  function rec(walk) {
    const u=walk.at(-1); if (walk.length===lim)return g.get(u).has(walk[0])?walk:null;
    for(const v of g.get(u)) {
      if(v>=walk[0]||walk.includes(v))continue;
      const end=rec([...walk,v]);if(end)return end;
    }
    return null;
  }
  for (const x of g.keys()){const c=rec([x]);if(c)return c;}
  return null;
}
let count=0, leaves=0,branched=0;
function allClosed(list) {
  count++; const g=normalize(list);
  if(!g){leaves++;return true;}
  for(const d of lengths) {
    const c=cycle(g,d);if(!c)continue;
    branched++;
    // Insert an equality by replacing both vertices' names in the unnormalised presentation.
    for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
      if(j-i<3||d-j+i<3)continue;
      const child=list.map(([x,k,y])=>[x===c[j]?c[i]:x,k,y===c[j]?c[i]:y]);
      if(!allClosed(child))return false;
    }
    return true;
  }
  return false;
}
console.log({width,lengths,allClosed:allClosed(E),count,leaves,branched});
