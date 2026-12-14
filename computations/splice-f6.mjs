// node splice-f6.mjs BASE.g6 CHOICES OUTPUT [seed] [repairs] [upgrades/repair] [shrink attempts] [--rank]
// Splice out adjacent pairs, preserving the identities of all surviving ports.
import fs from 'node:fs';

const [baseFile, choicesFile, output, seedArg] = process.argv.slice(2);
if (!output) throw Error('Usage: node splice-f6.mjs BASE.g6 CHOICES OUTPUT_PREFIX [seed]');
let seed = Number(seedArg ?? 64);
const repairBudget=Number(process.argv[6]??0);
const upgradeBudget=Number(process.argv[7]??0);
const shrinkBudget=Number(process.argv[8]??0);
let repairs=0;
function shuffle(items) {
  for (let i=items.length-1; i>0; i--) {
    seed = (Math.imul(seed,1664525)+1013904223)>>>0;
    const j = Math.floor((seed/4294967296)*(i+1));
    [items[i],items[j]] = [items[j],items[i]];
  }
  return items;
}

const data = [...fs.readFileSync(baseFile,'ascii').trim()].map(c => c.charCodeAt(0)-63);
if (data[0] !== 63 || data[1] === 63) throw Error('Expected medium-order graph6');
const n = data[1]*4096+data[2]*64+data[3];
const rows = Array.from({length:n},()=>[]);
let bit=0;
for(let y=1;y<n;y++) for(let x=0;x<y;x++,bit++) {
  if(data[4+Math.floor(bit/6)] & (1<<(5-bit%6))) {rows[x].push(y);rows[y].push(x);}
}
const choices = [...fs.readFileSync(choicesFile,'ascii').trim()].map(Number);
if(choices.length!==n || choices.some(c=>c<0||c>7) || rows.some(r=>r.length!==3)) throw Error('Invalid input');
const ports = 3*n, mate = new Int32Array(ports), alive = new Uint8Array(n).fill(1);
const vertex = p=>Math.floor(p/3);
for(let v=0;v<n;v++) for(let i=0;i<3;i++) {
  const w=rows[v][i];mate[3*v+i]=3*w+rows[w].indexOf(v);
}
const weights = [1,3,7,7,7,15,15,15];
const internal = choices.map(c=>[0,1,2].map(i=>[0,1,2].map(j=>
  c===0?0:c===1?1:c<=4?2+Number(3-i-j===c-2):3+2*Number(3-i-j===c-5))));
function setChoice(v,c){
  choices[v]=c;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)internal[v][i][j]=
    c===0?0:c===1?1:c<=4?2+Number(3-i-j===c-2):3+2*Number(3-i-j===c-5);
}
function pair(a,b) {mate[a]=b;mate[b]=a;}
function adjacent(a,b) {
  const v=vertex(a),w=vertex(b);
  return v===w || [0,1,2].some(i=>vertex(mate[3*v+i])===w);
}

const dist=new Int16Array(ports), visitNum=new Int32Array(ports);
const buckets=Array.from({length:64},()=>[]);
let run=0;
function cappedExternalLength(a,b) {
  // Distance between the two ports after removal of their joining edge.
  // The three pairwise port distances represent all internal shortest paths.
  for(const bucket of buckets) bucket.length=0;
  run++;visitNum[a]=run;dist[a]=0;buckets[0].push(a);
  const relax=(p,d)=>{
    if(d<=63 && (visitNum[p]!==run || d<dist[p])) {
      visitNum[p]=run;dist[p]=d;buckets[d].push(p);
    }
  };
  for(let d=0;d<=63;d++) {
    const q=buckets[d];
    for(let h=0;h<q.length;h++) {
      const p=q[h];if(dist[p]!==d)continue;
      if(p===b)return d+1;
      if(p!==a)relax(mate[p],d+1);
      const v=vertex(p),i=p%3;
      for(let j=0;j<3;j++)if(i!==j)relax(3*v+j,d+internal[v][i][j]);
    }
  }
  return 65;
}
function shortExternal(a,b){return cappedExternalLength(a,b)<=64;}

function repair(maxUpgrades) {
  // A base cycle pays its minimum block cost plus a bonus precisely when
  // the marked port is unused. Generate all cycles whose minimum is <=64.
  const floor=choices.map(c=>c<5?3:4),bonus=choices.map(c=>c<5?1:2);
  if(choices.some((c,v)=>alive[v]&&c<2))return false;
  const labels=choices.map(c=>c<5?c-2:c-5);
  const path=[],occupied=new Uint8Array(n), distance=new Int16Array(n),queue=new Int32Array(n);
  const cons=[],inc=Array.from({length:n},()=>[]);
  for(let s=0;s<n;s++)if(alive[s]){
    distance.fill(-1);distance[s]=0;queue[0]=s;let h=0,t=1;
    while(h<t){const v=queue[h++];for(let i=0;i<3;i++){
      const w=vertex(mate[3*v+i]);if(w>s&&distance[w]<0){distance[w]=distance[v]+1;queue[t++]=w;}
    }}
    function walk(v,spent){
      occupied[v]=1;path.push(v);
      for(let i=0;i<3;i++){
        const w=vertex(mate[3*v+i]);
        if(w===s&&path.length>=3&&path[1]<v){
          const terms=path.map((x,j)=>{
            const left=path[(j+path.length-1)%path.length],right=path[(j+1)%path.length];
            const port=[0,1,2].find(k=>{const dest=vertex(mate[3*x+k]);return dest!==left&&dest!==right;});
            inc[x].push([cons.length,port]);return [x,port];
          });
          cons.push({terms,need:65-spent});
        }else if(w>s&&!occupied[w]&&spent+floor[w]+3*(distance[w]-1)<=64&&spent+floor[w]<=64){
          walk(w,spent+floor[w]);
        }
      }
      path.pop();occupied[v]=0;
    }
    walk(s,floor[s]);
  }
  const slack=cons.map(({terms,need})=>terms.reduce((z,[v,j])=>z+(labels[v]===j?bonus[v]:0),-need));
  const bad=new Set(slack.map((d,i)=>d<0?i:-1).filter(i=>i>=0));
  const initial=bad.size;
  let upgrades=0;
  for(let step=0; step<25000 && bad.size;step++){
    const broken=[...bad];const c=cons[shuffle(broken)[0]];
    if((step===5000||step===11000||step===17000)&&upgrades<maxUpgrades){
      const points=new Set();
      for(const index of bad)for(const [v] of cons[index].terms){
        if(floor[v]===3)points.add(v);
        for(const [k] of inc[v])if(slack[k]<=0)for(const [w] of cons[k].terms)
          if(floor[w]===3)points.add(w);
      }
      const candidates=shuffle([...points]);
      if(candidates.length){
        const score=v=>inc[v].reduce((s,[t])=>s+(slack[t]<0?100:slack[t]===0?2:0),0);
        let chosen=candidates[0],bestScore=score(chosen);
        for(const v of candidates){const z=score(v);if(z>bestScore){bestScore=z;chosen=v;}}
        floor[chosen]=4;bonus[chosen]=2;upgrades++;
        for(const [t,i] of inc[chosen]){cons[t].need--;slack[t]+=1+Number(labels[chosen]===i);if(slack[t]>=0)bad.delete(t);}
        continue;
      }
    }
    const options=shuffle(c.terms.filter(([v,j])=>labels[v]!==j));
    if(!options.length)return false;
    let min=Infinity,best=options[0];
    if(step%11)for(const item of options){const [v,j]=item;let cost=0;
      for(const [t,k] of inc[v]){const d=bonus[v]*(Number(j===k)-Number(labels[v]===k));
        if(d)cost+=Math.min(0,slack[t])-Math.min(0,slack[t]+d);
      }
      if(cost<min){min=cost;best=item;}
    }
    const [v,j]=best;
    for(const [t,k] of inc[v]){slack[t]+=bonus[v]*(Number(j===k)-Number(labels[v]===k));
      if(slack[t]<0)bad.add(t);else bad.delete(t);
    }
    labels[v]=j;
  }
  if(bad.size){console.log('repair failed',repairs,cons.length,initial,bad.size);return false;}
  for(let v=0;v<n;v++)if(alive[v]){
    choices[v]=labels[v]+(floor[v]===3?2:5);
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)internal[v][i][j]=floor[v]-1+bonus[v]*Number(3-i-j===labels[v]);
  }
  weight+=8*upgrades;
  console.log('repair passed',repairs,cons.length,initial,'upgrades',upgrades);return true;
}

function save() {
  const active=Array.from({length:n},(_,v)=>v).filter(v=>alive[v]);
  const remap=new Map(active.map((v,i)=>[v,i]));
  const order=active.length;
  const bytes=[126,63+(order>>12),63+((order>>6)&63),63+(order&63)];
  let code=0,count=0;
  const types=[];
  for(let y=0;y<order;y++) {
    const v=active[y],neighbors=[0,1,2].map(i=>remap.get(vertex(mate[3*v+i])));
    const c=choices[v];
    const offset=c<=4?2:5;
    const marked=neighbors[c-offset];
    types.push(c<2?c:offset+[...neighbors].sort((a,b)=>a-b).indexOf(marked));
    for(let x=0;x<y;x++) {
      code=(code<<1)+Number(neighbors.includes(x));
      if(++count===6){bytes.push(63+code);count=code=0;}
    }
  }
  if(count)bytes.push(63+(code<<(6-count)));
  fs.writeFileSync(output+'.g6',Buffer.from([...bytes,10]));
  fs.writeFileSync(output+'.choices',types.join('')+'\n');
}

let weight=choices.reduce((s,c)=>s+weights[c],0), removed=0, tried=0;
for(let pass=0;pass<n/2;pass++) {
  let changed=0;
  for(const edge of shuffle(Array.from({length:ports},(_,i)=>i))) {
    const v=vertex(edge),other=mate[edge],w=vertex(other);
    if(!alive[v]||!alive[w]||edge>other)continue;
    const arms=[0,1,2].filter(i=>3*v+i!==edge).map(i=>3*v+i)
      .concat([0,1,2].filter(i=>3*w+i!==other).map(i=>3*w+i));
    const ends=arms.map(p=>mate[p]);
    for(const order of shuffle([[0,1,2,3],[0,2,1,3],[0,3,1,2]])) {
      const [a,b,c,d]=order.map(i=>ends[i]);
      if(adjacent(a,b)||adjacent(c,d))continue;
      pair(a,b);pair(c,d);tried++;
      let safe=!shortExternal(a,b)&&!shortExternal(c,d);
      if(!safe&&repairs<repairBudget){repairs++;alive[v]=alive[w]=0;
        const allowed=Math.floor((weights[choices[v]]+weights[choices[w]]-1)/8);
        safe=repair(Math.min(allowed,upgradeBudget));alive[v]=alive[w]=1;}
      if(safe) {
        alive[v]=alive[w]=0;removed+=2;changed++;
        weight-=weights[choices[v]]+weights[choices[w]];
        save();console.log({removed,weight,v,w,tried});break;
      }
      arms.forEach((p,i)=>pair(p,ends[i]));
    }
  }
  if(!changed)break;
}
console.log({removed,weight,tried});
if(shrinkBudget){
  let attempts=0;
  const all=Array.from({length:n},(_,i)=>i),eligible=v=>alive[v]&&choices[v]>=5;
  const order=process.argv.includes('--rank')?shuffle(all.filter(eligible)):shuffle(all).filter(eligible);
  if(process.argv.includes('--rank')){
    const priorities=new Map();
    for(const v of order){
      const old=choices[v];let best=0;
      for(let c=2;c<=4;c++){
        setChoice(v,c);
        const shortest=Math.min(...[0,1,2].map(i=>cappedExternalLength(3*v+i,mate[3*v+i])));
        best=Math.max(best,shortest);
      }
      setChoice(v,old);priorities.set(v,best);
    }
    order.sort((a,b)=>priorities.get(b)-priorities.get(a));
  }
  for(const v of order){
    const old=choices[v];let safe=false;
    for(const c of [old-3,...[2,3,4].filter(x=>x!==old-3)]){
      setChoice(v,c);
      if([0,1,2].every(i=>!shortExternal(3*v+i,mate[3*v+i]))){safe=true;break;}
    }
    if(!safe&&attempts<shrinkBudget){
      setChoice(v,old-3);attempts++;repairs++;safe=repair(0);
    }
    if(safe){weight-=8;save();console.log('shrunk',v,weight,attempts);}
    else setChoice(v,old);
  }
}
if(process.argv.includes('--fine')){
  for(const v of shuffle(Array.from({length:n},(_,i)=>i))){
    if(!alive[v])continue;
    const old=choices[v];let changed=false;
    for(let c=0;c<=4&&weights[c]<weights[old];c++){
      setChoice(v,c);
      if([0,1,2].every(i=>!shortExternal(3*v+i,mate[3*v+i]))){
        weight-=weights[old]-weights[c];save();changed=true;console.log('reduced',v,old,c,weight);break;
      }
    }
    if(!changed)setChoice(v,old);
  }
}
