// Enumerate connected graphs on at most 15 vertices with three vertices of degree two,
// all other degrees at least three, and no cycle of length four or eight.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const reference = JSON.parse(readFileSync(new URL('catalogue-15.json', import.meta.url)))[0].adj;
const bitIndex = bit => 31 - Math.clz32(bit);
const counts = Array.from({length:1 << 15}, (_, i) => {
    let n = 0;
    while (i) { i &= i-1; n++; }
    return n;
});

function isomorphic(a, b) {
    if (a.length !== b.length) return false;
    const n = a.length, image = Array(n).fill(-1);
    function extend(used) {
        let v = -1, options = [];
        for (let i=0; i<n; i++) if (image[i] < 0) {
            const choices = [];
            for (let j=0; j<n; j++) if (!(used & 1<<j) && counts[a[i]] === counts[b[j]]) {
                if (image.every((k,h) => k < 0 || ((a[i]>>h)&1) === ((b[j]>>k)&1)))
                    choices.push(j);
            }
            if (!choices.length) return false;
            if (v < 0 || choices.length < options.length) { v=i; options=choices; }
        }
        if (v < 0) return true;
        for (const j of options) {
            image[v]=j;
            if (extend(used|1<<j)) return true;
        }
        image[v]=-1;
        return false;
    }
    return extend(0);
}

function widthThree(adj, left) {
    if (!left) return true;
    for (let v=0; v<adj.length; v++) if (left & 1<<v) {
        const next=left ^ (1<<v), neighbors=adj[v] & next;
        if (counts[neighbors]>3) continue;
        const filled=adj.map((row,w) => neighbors & 1<<w ? row | (neighbors & ~(1<<w)) : row);
        if (widthThree(filled,next)) return true;
    }
    return false;
}

function cyclesThroughNewVertex(graph) {
    const ports=graph.map((row,v)=>counts[row]===2 ? 1<<v : 0).reduce((x,y)=>x|y,0);
    let powers=0;
    function extend(v,seen,length) {
        if (length>0 && (ports & 1<<v)) {
            const cycle=length+2;
            if (!(cycle & (cycle-1))) powers |= 1<<cycle;
        }
        let choices=graph[v] & ~seen;
        while (choices) {
            const bit=choices & -choices; choices-=bit;
            extend(bitIndex(bit),seen|bit,length+1);
        }
    }
    for (let v=0; v<graph.length; v++) if (ports & 1<<v) extend(v,1<<v,0);
    return powers;
}

function enumerate(n) {
    const all=(1<<n)-1, adj=Array(n).fill(0), graphs=[];
    let rows=0, accepted=0;

    function forbiddenEnds(v) {
        let ends=0;
        function walk(x, seen, length) {
            if (length===3 || length===7) ends |= 1<<x;
            if (length===7) return;
            let next=adj[x] & ~seen;
            while(next) {
                const bit=next & -next; next-=bit;
                walk(bitIndex(bit),seen|bit,length+1);
            }
        }
        walk(v,1<<v,0);
        return ends;
    }

    function row(open, ports) {
        if (!open) {
            if (ports===3) {
                accepted++;
                if (!graphs.some(other => isomorphic(other,adj))) graphs.push([...adj]);
            }
            return;
        }
        rows++;
        let v=-1, best=Infinity, possible=0, forcedPorts=0, availablePorts=0;
        for (let i=0; i<n; i++) if (open & 1<<i) {
            const degree=counts[adj[i]];
            if (!degree && open !== all) { availablePorts++; continue; }
            const choices=open & ~(adj[i] | 1<<i | forbiddenEnds(i));
            const attainable=degree+counts[choices];
            if (attainable<2) return;
            if (attainable===2) forcedPorts++;
            if (degree<=2) availablePorts++;
            // Select one discovered vertex; its complete neighborhood is fixed next.
            if (counts[choices]<best) { v=i; best=counts[choices]; possible=choices; }
            if (open===all) break; // by symmetry the root may be a degree-two vertex
        }
        if (v<0 || forcedPorts+ports>3 || (open!==all && availablePorts+ports<3)) return;

        function choose(candidates) {
            const degree=counts[adj[v]];
            if ((degree===2 && ports<3) || (degree>=3 && open!==all))
                row(open ^ (1<<v),ports+(degree===2));
            if (open===all && degree===2) return;
            if (degree+counts[candidates] < (ports===3 ? 3 : 2)) return;
            // In a C4-free graph all two-step paths from v have distinct other
            // ends. With at most three vertices of degree two this implies 2d-3<=n-1.
            if (2*(degree+1)-3 > n-1) return;
            const equivalent=new Set();
            while(candidates) {
                const bit=candidates & -candidates; candidates-=bit;
                const w=bitIndex(bit), history=adj[w];
                if (equivalent.has(history)) continue;
                equivalent.add(history);
                adj[v] |= bit; adj[w] |= 1<<v;
                choose(candidates & ~forbiddenEnds(v));
                adj[v] ^= bit; adj[w] ^= 1<<v;
            }
        }
        choose(possible);
    }
    row(all,0);
    console.log(n,'rows',rows,'accepted',accepted,'isomorphism classes',graphs.length,
        'degrees',graphs.map(g=>g.map(s=>counts[s]).sort((a,b)=>a-b).join('')));
    const expected={3:1,7:2,8:2,15:1};
    assert.equal(graphs.length,expected[n] ?? 0);
    for (const graph of graphs) assert(widthThree(graph,all));
    for (const graph of graphs) assert(cyclesThroughNewVertex(graph) & (1<<4 | 1<<8 | 1<<16));
    if (n===15) {
        const h15=reference.map(row=>row.reduce((mask,j)=>mask | 1<<j,0));
        assert(graphs.some(g=>isomorphic(g,h15)));
    }
    return graphs;
}

const sizes=process.argv.length>2 ? process.argv.slice(2).map(Number) :
    Array.from({length:13},(_,i)=>i+3);
for (const n of sizes) {
    assert(Number.isInteger(n) && n>=3 && n<=15);
    enumerate(n);
}
