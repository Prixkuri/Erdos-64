// node crosscheck_dec10_compact_shore.mjs 1 2 3 4 5 6
// k=1: real adjacent roots of degree >=2. k>=2: virtual shortcut.
import assert from 'node:assert/strict';
const idx = b => 31-Math.clz32(b);
function join(g,u,v){g[u]|=1<<v;g[v]|=1<<u;}
function dist(g,u){
  let front=1<<u,seen=front,d=0; const ans=Array(g.length).fill(Infinity);
  while(front){let next=0;
    while(front){let bit=front&-front;front^=bit;let v=idx(bit);ans[v]=d;next|=g[v];}
    front=next&~seen;seen|=front;++d;
  }return ans;
}
// Enumerate every simple forbidden cycle in the candidate REAL graph, only
// from its lowest numbered vertex. Never consult the shortcut during this test.
function bad(g){
  for(let s=0;s<g.length;++s){
    function dfs(v,mask,n){
      if ((n===4 || n===8) && (g[v]>>s&1)) return true;
      if(n===8)return false;
      let next=g[v]&~mask;
      while(next){let b=next&-next;next^=b;if(dfs(idx(b),mask|b,n+1))return true;}
      return false;
    }
    if(dfs(s,(1<<(s+1))-1,1))return true;
  }return false;
}
function verify(k){
  const seed=Array(k+1).fill(0), done=new Set(); let nodes=0, largest=0;
  for(let i=0;i<k;++i) join(seed,i,i+1);
  function prove(g){
    let key=g.join(','); if(done.has(key))return;
    assert(++nodes<2e6 && g.length<=28,'resource bound, incomplete');
    largest=Math.max(largest,g.length);
    let metric=g.slice(); join(metric,0,k);
    const n=g.length, ds=metric.map((_,i)=>dist(metric,i));
    let best=null;
    function choices(gen){
      const found=new Map();
      function submit(p){
        // A shortest path to repair a diameter condition has no shorter
        // preexisting subpath between any two already named vertices.
        for(let i=0;i<p.length;++i)for(let j=i+2;j<p.length;++j)
          if(p[i]<n&&p[j]<n&&ds[p[i]][p[j]]<j-i)return false;
        let h=g.slice();
        for(let i=1;i<p.length;++i){let a=p[i-1],b=p[i];
          if(k>1 && ((a===0&&b===k)||(a===k&&b===0)))continue;
          while(h.length<=Math.max(a,b))h.push(0);
          join(h,a,b);
        }
        if(k>1 && dist(h,0)[k]<k)return false;
        if(!bad(h))found.set(h.join(','),h);
        return best!==null&&found.size>=best.length;
      }
      gen(submit);
      if(best===null||found.size<best.length)best=[...found.values()];
    }
    for(let a=0;a<n;++a)for(let b=a+1;b<n;++b){
      if(ds[a][b]<=3||best?.length===0)continue;
      choices(send=>{
        if(send([a,b]))return;
        for(let x=0;x<=n;++x){
          if(x===a||x===b)continue;
          if(send([a,x,b]))return;
        }
        for(let x=0;x<=n;++x){
          if(x===a||x===b)continue;
          for(let y=0;y<=n+Number(x===n);++y){
            if(y===x||y===a||y===b)continue;
            if(send([a,x,y,b]))return;
          }
        }
      });
    }
    if(best===null)for(let a=0;a<n;++a){
      let count=0,row=g[a];while(row){row&=row-1;++count;}
      if(count>=((a===0||a===k)?2:3)||best?.length===0)continue;
      choices(send=>{
        for(let b=0;b<=n;++b){
          if(a===b||(metric[a]>>b&1))continue;
          if(send([a,b]))return;
        }
      });
    }
    assert(best!==null,'completed graph '+key);
    for(const h of best)prove(h);
    done.add(key);
  }
  prove(seed);return {k,nodes,largest};
}
for(const a of process.argv.slice(2)){
  const k=Number(a);assert(Number.isInteger(k)&&1<=k&&k<=6);console.log(verify(k));
}
