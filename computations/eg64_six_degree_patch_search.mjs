// Generate short-path subgraphs with one or more triangles at the degree-six hub.
// Use eg64_six_degree_patch_faces.py to test the resulting plane embeddings.
const g = Array.from({length:110},()=>[]);
const x=6, triangleStarts=[...(process.argv[2]??'0')].map(Number), outside={};
let n=7;
function link(a,b){g[a].push(b);g[b].push(a);}
function unlink(a,b){g[a].pop();g[b].pop();}
for(let u=0;u<6;u++)link(u,x);
for(const a of triangleStarts){
    const b=(a+1)%6;link(a,b);
    for(const u of [a,b]){outside[u]=n++;link(u,outside[u]);}
}
const requests=[];
const triples=[];
function request(a,b,max,blockedSpokes=[],deleted=[]){
    requests.push({a,b,max,blockedSpokes,deleted});
}
if(triangleStarts.length===1)
    for(const [a,b] of [[2,4],[3,5],[3,4],[2,3],[4,5]])request(a,b,5,[0,1,2,3,4,5]);
for(const p of triangleStarts){
    const q=(p+1)%6;
    for(const s of [(p+2)%6,(p+5)%6]){
        const sites=[outside[p],outside[q],s];
        triples.push({sites,blockedSpokes:[s],deleted:[p,q]});
        for(const [a,b] of [[sites[0],sites[1]],[sites[0],s],[sites[1],s]])
            request(a,b,6,[s],[p,q]);
    }
}
for(let t=0;t<6;t++){
    const tri=[t,(t+1)%6,(t+2)%6];
    triples.push({sites:tri,blockedSpokes:tri,deleted:[]});
    const hasPair=triangleStarts.some(p=>tri.includes(p)&&tri.includes((p+1)%6));
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)request(tri[i],tri[j],hasPair?7:6,tri);
}
const seen=new Uint8Array(110), excursions=[];
function forbidden(a,b){
    function walk(u,d){
        if(u===b)return d===3||d===7||d===15||d===31;
        if(d>=Math.min(n-1,31))return false;
        seen[u]=1;
        for(const v of g[u])if(!seen[v]&&walk(v,d+1)){seen[u]=0;return true;}
        seen[u]=0;return false;
    }
    return walk(a,0);
}
function cross(a,b,c,d){
    if(a>b)[a,b]=[b,a];
    return a!==c&&a!==d&&b!==c&&b!==d&&(a<c&&c<b)!==(a<d&&d<b);
}
function decompose(path, r){
    const p=[...path];
    if(r.deleted.length){
        const left=r.deleted.find(v=>outside[v]===p[0]),right=r.deleted.find(v=>outside[v]===p.at(-1));
        if(left!==undefined)p.unshift(left);
        if(right!==undefined)p.push(right);
    }
    const arcs=[];let cur=[];
    for(const u of p){
        if(u===x){cur=[];continue;}
        if(u<6){
            if(cur.length)arcs.push([...cur,u]);
            cur=[u];
        }else if(cur.length)cur.push(u);
    }
    return arcs;
}
function canMeet(arcs){
    const all=[...excursions,...arcs];
    for(const p of arcs)for(const q of all)
        if(cross(p[0],p.at(-1),q[0],q.at(-1))&&!p.some(v=>q.includes(v)))return false;
    return true;
}
function usable(u,v,r){
    if(r.deleted.includes(u)||r.deleted.includes(v))return false;
    return !(u===x&&r.blockedSpokes.includes(v)||v===x&&r.blockedSpokes.includes(u));
}
function distance(a,b,r){
    const queue=[a],d=new Int16Array(n).fill(-1);d[a]=0;
    for(let i=0;i<queue.length;i++){
        const u=queue[i];if(u===b)return d[u];
        for(const v of g[u])if(d[v]<0&&usable(u,v,r)){d[v]=d[u]+1;queue.push(v);}
    }
    return Infinity;
}
const stop=requests.length, counts=Array(stop+1).fill(0);
function diskNecessary(){
    const all=[];
    function walk(p){
        const u=p.at(-1);
        if(u<6&&p.length>1){if(u>p[0])all.push(p);return;}
        for(const v of g[u])if(v!==x&&!p.includes(v))walk([...p,v]);
    }
    for(let i=0;i<6;i++)walk([i]);
    for(const p of all)for(const q of all)
        if(cross(p[0],p.at(-1),q[0],q.at(-1))&&!p.some(v=>q.includes(v)))return false;
    return true;
}
function fill(stage){
    if(!diskNecessary())return;
    counts[stage]++;
    if(stage===stop){
        exact();
        return;
    }
    const r=requests[stage];
    if(distance(r.a,r.b,r)<=r.max){fill(stage+1);return;}
    grow(r,()=>fill(stage+1));
}
const bounds=[[2,5,7],[3,4,7],[3,5,6],[1,7,8]];
let hits=0;
function exact(){
    if(!diskNecessary())return;
    for(const t of triples){
        const [a,b,c]=t.sites,ps=[[a,b],[a,c],[b,c]];
        const ds=ps.map(([a,b])=>distance(a,b,t)), so=[...ds].sort((a,b)=>a-b);
        for(const limit of bounds){
            if(!so.every((d,i)=>d>=limit[i]))continue;
            const max=ps.map((_,j)=>Math.max(...limit.filter((b,i)=>ds[j]>=b&&ds.filter(d=>d<b).length<=i))-1);
            for(let j=0;j<ps.length;j++){
                const [a,b]=ps[j];
                if(max[j]>=1)grow({...t,a,b,max:max[j]},exact);
            }
            return;
        }
    }
    hits++;
    console.log('patch',JSON.stringify(g.slice(0,n)));
}
function grow(r,done){
    function visit(path){
        const u=path.at(-1),d=path.length-1;
        if(u===r.b){
            const arcs=decompose(path,r);
            if(canMeet(arcs)){
                excursions.push(...arcs);done();
                for(const arc of arcs)excursions.pop();
            }
            return;
        }
        if(d===r.max)return;
        for(const v of g[u])if(!path.includes(v)&&usable(u,v,r))visit([...path,v]);
        if(g[u].length>=(u===x?6:3))return;
        const lim=n;
        for(let v=0;v<=lim;v++){
            if(v===x||(v!==r.b&&d===r.max-1)||g[v].length>=3||g[u].includes(v)||path.includes(v)||!usable(u,v,r))continue;
            if(u<6&&v<6)continue; // 01 is the sole adjacent pair.
            if(v!==lim&&forbidden(u,v))continue;
            if(v===lim)n++;
            link(u,v);visit([...path,v]);unlink(u,v);
            if(v===lim)n--;
        }
    }
    visit([r.a]);
}
fill(0);
console.log('counts',JSON.stringify(counts),'compatible',hits);
