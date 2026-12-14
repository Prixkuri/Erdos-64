// node crosscheck_dec10_compact_shore_d4.mjs SECONDS_PER_SEED k...
// Complete subgraph refutation. A cap is reported as incomplete.
import assert from 'node:assert/strict';
const idx=b=>31-Math.clz32(b);
const maxStates=Number(process.env.EG64_MAX_STATES??4000000);
assert(Number.isSafeInteger(maxStates)&&maxStates>=1);
const maxDegree=Number(process.env.EG64_REAL_MAX_DEGREE??0);
assert(Number.isSafeInteger(maxDegree)&&maxDegree>=0);
// Integers below 2^52 represent the rows exactly. Use fast bitwise BFS/DFS
// on small graphs; at larger orders convert a row to its two 32-bit words.
const powers=Array.from({length:52},(_,i)=>2**i);
function has(row,i){return (i<32?row>>>i:Math.floor(row/4294967296)>>>(i-32))&1;}
function add(g,a,b){if(!has(g[a],b)){g[a]+=powers[b];g[b]+=powers[a];}}
function bits(x){let n=0;while(x){x&=x-1;n++;}return n;}
function degree(x){return bits(x>>>0)+bits(Math.floor(x/4294967296));}
function lists(g){return g.map(row=>{const out=[];
  for(let off of [0,32]){let x=off?Math.floor(row/4294967296):row>>>0;
    while(x){let b=x&-x;x^=b;out.push(off+idx(b));}}return out;});}
function ds(g,a){let f=1<<a,seen=f,ans=Array(g.length).fill(99),d=0;
  if(g.length>31){const adj=lists(g),q=[a];ans[a]=0;
    for(let i=0;i<q.length;i++){const u=q[i];for(const v of adj[u])if(ans[v]===99){ans[v]=ans[u]+1;q.push(v);}}
    return ans;}
  while(f){let next=0;while(f){let b=f&-f;f^=b;ans[idx(b)]=d;next|=g[idx(b)];}f=next&~seen;seen|=f;++d;}return ans;}
function lengths(g,a){const result=new Int32Array(g.length);
  if(g.length>31){const adj=lists(g),used=new Uint8Array(g.length);
    function big(v,l){result[v]|=1<<l;if(l===15)return;
      used[v]=1;for(const w of adj[v])if(!used[w])big(w,l+1);used[v]=0;}
    big(a,0);return result;}
  function dfs(v,seen,l){result[v]|=1<<l;if(l===15)return;
    let rest=g[v]&~seen;while(rest){let b=rest&-rest;rest^=b;dfs(idx(b),seen|b,l+1);}}
  dfs(a,1<<a,0);return result;
}
function verify(k,seconds){
 const deadline=Date.now()+seconds*1000, seen=new Set();let states=0,maxN=0;
 function walk(g){
  const key=g.join('.');if(seen.has(key))return;
  const n=g.length;if(n>47)throw 'order cutoff';if(states>=maxStates)throw 'node cutoff';if(Date.now()>deadline)throw 'time cutoff';
  states++;maxN=Math.max(n,maxN);
  let metric=g.slice(); add(metric,0,k);
  const d=metric.map((_,a)=>ds(metric,a)), memo=[], far=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(d[a][b]>4)far.push([d[a][b],a,b]);
  far.sort((x,y)=>y[0]-x[0]);
  let best=null;
  function tryGroup(a,target){
    const out=new Map(),p=[a],outside=[0];
    function finish(){
      const ears=[];
      for(let i=0,j=1;j<p.length;j++)if(p[j]<n||j===p.length-1){
        if(outside[j]>outside[i])ears.push([p[i],p[j],j-i,i]);
        i=j;
      }
      let h=g.slice();while(h.length<=Math.max(...p))h.push(0);
      for(const [a,b,len,i] of ears){
        if(b<n){const row=memo[a]??=lengths(g,a);
          if([4,8,16].some(v=>v>len&&(row[b]&(1<<(v-len)))))return false;
        }
        for(let j=i;j<i+len;j++)add(h,p[j],p[j+1]);
      }
      if(maxDegree&&h.some(row=>degree(row)>maxDegree))return false;
      if(ears.length>1){
        // Every new cycle uses the first edge of at least one new ear.
        for(const [a,,len,i] of ears){const b=p[i+1];
          h[a]-=powers[b];h[b]-=powers[a];
          const bad=lengths(h,a)[b]&((1<<3)|(1<<7)|(1<<15));
          add(h,a,b);if(bad)return false;
        }
      }
      if(k>1&&ds(h,0)[k]<k)return false;
      out.set(h.join('.'),h);return best!==null&&out.size>=best.length;
    }
    if(target<0){
      for(let b=0;b<=n;b++)if(b!==a&&!has(metric[a],b)){
        p.push(b);outside.push(1);let stop=finish();p.pop();outside.pop();if(stop)break;
      }
    }else{
      function next(w,last,used,fresh,goal){
        const old=w<n,prev=p[p.length-1],j=p.length;
        let ext=outside[j-1]+Number(!(old&&prev<n&&has(metric[prev],w)));
        if(old){
          for(let i=0;i<j;i++)if(p[i]<n){
            // Shortest witness, then one with fewest edges outside the metric seed graph.
            if(d[p[i]][w]<j-i||(ext>outside[i]&&d[p[i]][w]===j-i))return false;
          }
          if(!last&&d[w][target]<goal-j)return false;
        }
        p.push(w);outside.push(ext);
        let stop=false;
        if(last)stop=finish();
        else if(j+1===goal)stop=next(target,true,used|(1<<w),fresh,goal);
        else for(let x=0;x<=n&&!stop;x++){
          const z=x===n?n+fresh:x;
          if(z!==target&&!p.includes(z))
            stop=next(z,false,used|(1<<w),fresh+Number(x===n),goal);
        }
        p.pop();outside.pop();return stop;
      }
      for(let l=1;l<=4;l++){
        let stop=false;
        if(l===1)stop=next(target,true,1<<a,0,l);
        else for(let x=0;x<=n&&!stop;x++)if(x!==a&&x!==target)
          stop=next(x,false,1<<a,Number(x===n),l);
        if(stop)break;
      }
    }
    if(best===null||out.size<best.length)best=[...out.values()];
  }
  if(far.length){for(const [,a,b] of far){tryGroup(a,b);if(!best.length)break;}}
  else for(let a=0;a<n;a++)if(degree(g[a])<(a===0||a===k?2:3)){
    tryGroup(a,-1);if(!best.length)break;
  }
  assert(best!==null,'completed example '+key);
  for(const h of best)walk(h);
  if(seen.size>=150000)seen.clear(); // replaying states cannot create a false closure
  seen.add(key);
 }
 let seed=Array(k+1).fill(0);for(let i=0;i<k;i++)add(seed,i,i+1);
 try{walk(seed);return {k,status:'closed',states,maxN};}
 catch(e){if(typeof e!=='string'||!e.endsWith('cutoff'))throw e;return {k,status:e,states,maxN};}
}
let [seconds,...ks]=process.argv.slice(2).map(Number);
assert(seconds>0&&ks.every(i=>Number.isInteger(i)&&i>=1&&i<=8));
for(const k of ks)console.log({...verify(k,seconds),maxDegree});
