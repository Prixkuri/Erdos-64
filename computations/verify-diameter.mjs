// Finite search for a non-induced subgraph witnessing the diameter obstruction.
// Node.js standard library only. Use "general" to test diameter three without a bipartition.
import assert from 'node:assert/strict';

const mode = process.argv[2] ?? 'bipartite';
const modes = {bipartite:[true,4], general:[false,3], general4:[false,4],
               bipartite6:[true,5], radius2:[false,2]};
assert(Object.hasOwn(modes,mode));
const [bipartite,distanceLimit] = modes[mode];
const options=process.argv.slice(3);
const shortest=options.includes('--shortest');
const seeds=options.filter(value=>value!=='--shortest');
const starts = seeds.length ? seeds.map(Number) :
    ({bipartite:[6,10], general:[3,5,6,7], general4:[3,5,6,7,9], bipartite6:[6,10,12],
      radius2:[0]})[mode];
const nodeLimit = 100000;
// A path extension can temporarily add four fresh vertices; keep all masks within 31 bits.
const orderLimit = mode==='bipartite6' || mode==='general4' ? 27 : 24;

function index(bit) { return 31-Math.clz32(bit); }
function count(mask) {
    let n=0;
    while (mask) { mask &= mask-1; n++; }
    return n;
}

function join(rows, a, b) {
    rows[a] |= 1 << b;
    rows[b] |= 1 << a;
}

function distanceRows(rows) {
    return rows.map((_,v) => {
        const result=Array(rows.length).fill(-1);
        result[v]=0;
        const queue=[v];
        for (let i=0; i<queue.length; i++) {
            const x=queue[i];
            let neighbors=rows[x];
            while (neighbors) {
                const bit=neighbors & -neighbors; neighbors-=bit;
                const y=index(bit);
                if (result[y]!==-1) continue;
                result[y]=result[x]+1;
                queue.push(y);
            }
        }
        return result;
    });
}

// Search the completed graph itself, rather than only cycles using a new edge.
function hasForbiddenCycle(rows, forbidden) {
    for (let root=0; root<rows.length; root++) {
        const larger=~((1 << (root+1))-1);
        function walk(at, visited, vertices) {
            if ((rows[at] & (1<<root)) && (forbidden & (1<<vertices))) return true;
            if (vertices===16) return false;
            let next=rows[at] & larger & ~visited;
            while (next) {
                const bit=next & -next; next-=bit;
                if (walk(index(bit),visited|bit,vertices+1)) return true;
            }
            return false;
        }
        if (walk(root,1<<root,1)) return true;
    }
    return false;
}

function verify(girth) {
    let forbidden=(1<<4)|(1<<8);
    if (mode!=='general' && mode!=='radius2') forbidden |= 1<<16;
    for (let k=3; k<girth; k++) forbidden |= 1<<k;
    const seed=Array(mode==='radius2' ? 2 : girth).fill(0);
    if (mode==='radius2') join(seed,0,1);
    else for (let i=0; i<girth; i++) join(seed,i,(i+1)%girth);
    const done=new Set();
    let nodes=0, maxOrder=0;
    const extended=mode==='general4' || mode==='bipartite6';
    const deadline=extended ? Date.now()+600000 : Infinity;

    function check(rows) {
        const key=rows.join(',');
        if (done.has(key)) return;
        assert(++nodes<=nodeLimit && rows.length<=orderLimit,
            'resource limit, proof incomplete at '+nodes+' states and order '+rows.length);
        assert(Date.now()<deadline,'time limit, proof incomplete at '+nodes+' states');
        maxOrder=Math.max(maxOrder,rows.length);
        const distance=distanceRows(rows);
        let best=null;
        function candidates(enumerate) {
            const choices=new Map();
            function submit(path) {
                assert(Date.now()<deadline,'time limit, proof incomplete at '+nodes+' states');
                const next=rows.slice();
                for (const v of path) while (next.length<=v) next.push(0);
                for (let i=1; i<path.length; i++) join(next,path[i-1],path[i]);
                const k=next.join(',');
                if (!choices.has(k) && !hasForbiddenCycle(next,forbidden)) choices.set(k,next);
                return best===null || choices.size<best.length;
            }
            enumerate(submit);
            if (best===null || choices.size<best.length) best=[...choices.values()];
        }
        // For bipartite diameter D, checking the parity of D-1 suffices: reach
        // a neighbor of the target first for the other parity.
        const roots=mode==='radius2' ? 1 : rows.length;
        for (let a=0; a<roots; a++) for (let b=a+1; b<rows.length; b++) {
            if (distance[a][b]<=distanceLimit ||
                (bipartite && distance[a][b]%2 !== distanceLimit%2)) continue;
            candidates(submit => {
                const first=bipartite && distanceLimit%2===0 ? 2 : 1;
                for (let length=first; length<=distanceLimit; length+=bipartite?2:1) {
                    const path=[a];
                    function generate(used,freshCount) {
                        if (path.length===length) return submit([...path,b]);
                        // Distinct fresh internal vertices can be numbered in path order.
                        for (let w=0; w<=rows.length; w++) {
                            if (w===b || (w<rows.length && (used & 1<<w))) continue;
                            if (w<rows.length && bipartite && (distance[a][w]-path.length)%2) continue;
                            // A shortest witnessing path has no shorter old subpath
                            // between any two of its vertices already in the given graph.
                            if (shortest && w<rows.length && (
                                distance[w][b]<length-path.length ||
                                path.some((u,i)=>u<rows.length && distance[u][w]<path.length-i)
                            )) continue;
                            const fresh=w===rows.length;
                            const v=fresh ? rows.length+freshCount : w;
                            path.push(v);
                            const keep=generate(used|1<<v,freshCount+Number(fresh));
                            path.pop();
                            if (!keep) return false;
                        }
                        return true;
                    }
                    if (!generate(1<<a,0)) break;
                }
            });
            if (!best.length) break;
        }
        if (best===null) for (let a=0; a<rows.length; a++) {
            if (count(rows[a])>=3) continue;
            candidates(submit => {
                for (let w=0; w<=rows.length; w++) {
                    if (w===a || (w<rows.length && (rows[a] & 1<<w))) continue;
                    if (w<rows.length && bipartite && !(distance[a][w]%2)) continue;
                    if (!submit([a,w])) return;
                }
            });
            if (!best.length) break;
        }
        assert(best!==null,'satisfying graph: '+rows.join(','));
        for (const next of best) check(next);
        done.add(key); // mark only after all its descendants closed
    }
    check(seed);
    console.log(mode,mode==='radius2' ? 'one-edge seed' : 'girth '+girth,
        'closed states',nodes,'maximum order',maxOrder);
}

for (const g of starts) verify(g);
