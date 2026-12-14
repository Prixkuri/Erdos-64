// Check a proof for the diameter-four triangle case, using only the Node.js standard library.
// Each line selects a necessary constraint for its graph, after every surviving child line.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';

const proved=new Set();
const filename=process.argv[2] ?? 'diameter-four-triangle-proof.txt.gz';
const bytes=readFileSync(filename);
const file=(filename.endsWith('.gz') ? gunzipSync(bytes) : bytes).toString('utf8');
let pathCount=0;

function distances(rows,start) {
    const dist=Array(rows.length).fill(Infinity), queue=[start];
    dist[start]=0;
    for (let pos=0;pos<queue.length;pos++) {
        const x=queue[pos];
        for (let y=0;y<rows.length;y++) if ((rows[x] & 1<<y) && dist[y]===Infinity) {
            dist[y]=dist[x]+1;
            queue.push(y);
        }
    }
    return dist;
}

function closesForbidden(rows,x,y) {
    // Search the graph before adding xy for a simple xy path of length 3, 7 or 15.
    function visit(v,depth,used) {
        if ((rows[v] & 1<<y) && (depth===2 || depth===6 || depth===14)) return true;
        if (depth>=14 || (depth>=6 && rows.length<16) || (depth>=2 && rows.length<8)) return false;
        let next=rows[v] & ~used & ~(1<<y);
        while (next) {
            const one=next & -next;
            next^=one;
            if (visit(31-Math.clz32(one),depth+1,used|one)) return true;
        }
        return false;
    }
    return visit(x,0,1<<x);
}

function verify(a,b,original) {
    const n=original.length, rows=original.slice();
    assert(n<=27,'32-bit masks require room for three more vertices');
    assert(Number.isInteger(a) && a>=0 && a<n);
    const edge=(u,v)=>Boolean(rows[u] & 1<<v);
    function extend(x,y,visit) {
        const fresh=y===rows.length;
        if (fresh) rows.push(0);
        if (edge(x,y)) {visit();return;}
        if (!fresh && closesForbidden(rows,x,y)) return;
        rows[x]^=1<<y; rows[y]^=1<<x;
        visit();
        rows[x]^=1<<y; rows[y]^=1<<x;
        if (fresh) rows.pop();
    }
    function requireChild() {
        pathCount++;
        assert(proved.has(rows.join(',')),'missing child '+rows.join(','));
    }
    if (b===-1) {
        assert(original.reduce((sum,row)=>sum+Boolean(row & 1<<a),0)<3);
        for (let w=0;w<=n;w++) if (w!==a && !edge(a,w)) extend(a,w,requireChild);
        return;
    }
    assert(Number.isInteger(b) && b>=0 && b<n && a!==b);
    const dist=original.map((_,v)=>distances(original,v));
    assert(dist[a][b]>4);
    const path=[a], added=[0];
    for (let length=1;length<=4;length++) {
        function grow() {
            const index=path.length, x=path.at(-1);
            // Old graph vertices can be reused off the path. All fresh vertices are interchangeable.
            const choices=index===length ? [b] : [...original.keys(), rows.length];
            for (const y of choices) {
                if ((index<length && y===b) || path.includes(y)) continue;
                const count=added.at(-1)+Number(x>=n || y>=n || !(original[x] & 1<<y));
                if (y<n && path.some((v,i)=>v<n && (dist[v][y]<index-i ||
                    (dist[v][y]===index-i && added[i]<count)))) continue;
                extend(x,y,()=>{
                    if (index===length) {requireChild();return;}
                    path.push(y); added.push(count);
                    grow();
                    path.pop(); added.pop();
                });
            }
        }
        grow();
    }
}

for (const line of file.trimEnd().split(/\r?\n/)) {
    const [a,b,...rows]=line.split(' ').map(Number);
    const key=rows.join(',');
    assert(!proved.has(key));
    verify(a,b,rows);
    proved.add(key);
}
assert(proved.has('14,21,35,1,2,4'),'missing triangle with three private neighbors');
console.log('Closed',proved.size,'states with',pathCount,'surviving child checks.');
