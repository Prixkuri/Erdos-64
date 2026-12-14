// Enumerate local configurations A 1_S = e_j in cubic graphs with no dyadic
// cycle up to the cutoff. Only the edges incident to S are needed.
// node unit-support.mjs SIZE [CUTOFF]. Counts labelled configurations for
// each canonical induced disjoint union of cycles and isolated vertices on S.
const size=Number(process.argv[2]),cutoff=Number(process.argv[3]??32);
if(size<1||!(size%2)||size>23)throw Error('expected odd size through 23');
const report={};
function pattern(parts,isolates){
  const adj=Array.from({length:3*size},()=>[]),seen=new Uint8Array(3*size);
  let v=0,top=size;
  const add=(a,b)=>{adj[a].push(b);adj[b].push(a);};
  for(const c of parts){
    for(let i=0;i<c;i++)add(v+i,v+(i+1)%c);
    v+=c;
  }
  function forbidden(a,b){
    function dfs(x,d){
      if(x===b){const l=d+2;return l>=4&&l<=cutoff&&(l&(l-1))===0;}
      if(d>=cutoff-2)return false;
      seen[x]=1;
      for(const y of adj[x])if(!seen[y]&&dfs(y,d+1)){seen[x]=0;return true;}
      seen[x]=0;return false;
    }
    return dfs(a,0);
  }
  const totals=[0,0], examples=[];
  function block(B,callback){
    for(let i=0;i<B.length;i++)for(let j=0;j<i;j++)if(forbidden(B[i],B[j]))return;
    const hub=top++;
    for(const x of B)add(x,hub);
    callback();
    for(const x of B)adj[x].pop();
    adj[hub].length=0;top--;
  }
  function complete(first,slot){
    let a=0;while(a<size&&adj[a].length===3)a++;
    if(a===size){
      if(!totals[slot])examples[slot]=adj.slice(0,top).map(row=>[...row]);
      totals[slot]++;return;
    }
    for(let b=Math.max(a+1,first);b<size;b++)if(adj[b].length<3)
      block([a,b],()=>complete(adj[a].length===3?0:b+1,slot));
  }
  for(let a=0;a<size;a++){
    block([a],()=>complete(0,0));
    for(let b=a+1;b<size;b++)for(let c=b+1;c<size;c++)
      block([a,b,c],()=>complete(0,1));
  }
  report[parts.join('+')+';isolated='+isolates]={totals,examples};
}
function shapes(remain,parts){
  pattern(parts,remain);
  for(let c=Math.max(3,parts.at(-1)??3);c<=remain;c++)if(c>cutoff||(c&(c-1)))
    shapes(remain-c,[...parts,c]);
}
shapes(size,[]);
console.log(JSON.stringify(report));
