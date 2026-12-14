// Exact checker for a finite proof tree of abelian regular graph covers.
// Independent of the producer's Hermite reduction. Node.js, standard library only.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function gcd(a,b) {
    while (b) [a,b]=[b,a%b];
    return a<0n ? -a : a;
}

// Fraction-free determinant; row swaps account for vanishing diagonal pivots.
function det(rows) {
    if (!rows.length) return 1n;
    const a=rows.map(row=>row.slice());
    let prev=1n,sign=1n;
    for (let i=0;i<a.length-1;i++) {
        const p=a.findIndex((r,j)=>j>=i && r[i]!==0n);
        if (p<0) return 0n;
        if (p!==i) {[a[i],a[p]]=[a[p],a[i]];sign=-sign;}
        for (let j=i+1;j<a.length;j++) for (let k=i+1;k<a.length;k++) {
            const num=a[j][k]*a[i][i]-a[j][i]*a[i][k];
            assert(num%prev===0n);
            a[j][k]=num/prev;
        }
        prev=a[i][i];
    }
    return sign*a.at(-1).at(-1);
}

function coordinates(basis,dimension) {
    const rank=basis.length, pivots=[];
    const tmp=basis.map(row=>row.slice());
    for (let col=0;col<dimension && pivots.length<rank;col++) {
        const i=pivots.length;
        const j=tmp.findIndex((row,k)=>k>=i && row[col]!==0n);
        if (j<0) continue;
        [tmp[i],tmp[j]]=[tmp[j],tmp[i]];
        for (let k=i+1;k<rank;k++) if (tmp[k][col]) {
            const f=tmp[k][col], p=tmp[i][col];
            tmp[k]=tmp[k].map((x,t)=>p*x-f*tmp[i][t]);
        }
        pivots.push(col);
    }
    assert.equal(pivots.length,rank,'dependent rows in certificate basis');
    const matrix=basis.map(row=>pivots.map(j=>row[j]));
    const divider=det(matrix);
    const cof=matrix.map((_,i)=>pivots.map((__,j)=>{
        const minor=matrix.filter((_,k)=>k!==i).map(row=>row.filter((_,k)=>k!==j));
        return (i+j)%2 ? -det(minor) : det(minor);
    }));
    return function coords(v) {
        const coeff=cof.map(row=>row.reduce((sum,x,j)=>sum+x*v[pivots[j]],0n));
        if (coeff.some(x=>x%divider!==0n)) return null;
        const c=coeff.map(x=>x/divider);
        for (let j=0;j<dimension;j++) {
            if (basis.reduce((s,row,i)=>s+c[i]*row[j],0n)!==v[j]) return null;
        }
        return c;
    };
}

// Do r or r+1 integer vectors generate all of Z^r? Their index is the gcd of the r-minors.
function generates(rows,r) {
    if (rows.length===r) return gcd(det(rows),0n)===1n;
    if (rows.length!==r+1) return false;
    let index=0n;
    for (let i=0;i<rows.length && index!==1n;i++) {
        index=gcd(index,det(rows.filter((_,j)=>j!==i)));
    }
    return index===1n;
}

function verify(filename) {
    const {edges,nodes}=JSON.parse(readFileSync(filename,'utf8'));
    assert(edges.length && nodes.length);
    for (const e of edges) assert(e.length===2 && e.every(v=>Number.isSafeInteger(v) && v>=0) && e[0]!==e[1]);
    const order=1+Math.max(...edges.flat()), dimension=edges.length-order+1;
    const forest=Array.from({length:order},()=>[]), arc=new Map();
    let chord=0;
    for (const [a,b] of edges) {
        assert(!arc.has(`${a},${b}`),'multiple edge');
        const reached=new Set([a]);
        for (const v of reached) for (const w of forest[v]) reached.add(w);
        let label=0;
        if (reached.has(b)) label=++chord;
        else {forest[a].push(b);forest[b].push(a);}
        arc.set(`${a},${b}`,label); arc.set(`${b},${a}`,-label);
    }
    assert.equal(chord,dimension,'disconnected base graph');
    const rows=nodes.map(({basis,cycle})=>{
        for (const r of basis) assert(r.length===dimension && r.every(Number.isSafeInteger));
        const B=basis.map(r=>r.map(x=>BigInt(x)));
        return {B,coords:coordinates(B,dimension),cycle,children:new Set()};
    });
    const roots=rows.filter(n=>n.B.length===0);
    assert.equal(roots.length,1,'require unique zero-lattice root');
    let collisions=0;
    for (const parent of rows) {
        const {cycle,B}=parent;
        assert(cycle.length>=4 && Number.isInteger(Math.log2(cycle.length)),'length must be a power of two');
        assert(cycle.every(v=>Number.isSafeInteger(v) && v>=0 && v<order));
        const pos=Array(dimension).fill(0n), prior=new Map(), differences=new Map();
        for (let t=0;t<cycle.length;t++) {
            const v=cycle[t], w=cycle[(t+1)%cycle.length];
            if (!prior.has(v)) prior.set(v,[]);
            for (const earlier of prior.get(v)) {
                const d=pos.map((x,i)=>x-earlier[i]);
                assert(parent.coords(d)===null,'cycle repeats a vertex modulo the current lattice');
                differences.set(d.join(','),d);
                collisions++;
            }
            prior.get(v).push(pos.slice());
            const step=arc.get(`${v},${w}`);
            assert(step!==undefined,'non-edge in circuit');
            if (step) pos[Math.abs(step)-1]+=step>0 ? 1n : -1n;
        }
        assert(parent.coords(pos)!==null,'circuit has nonzero net voltage in quotient');
        const candidates=[];
        for (const child of rows) {
            if (child.B.length!==B.length && child.B.length!==B.length+1) continue;
            const c=B.map(child.coords);
            if (c.every(x=>x!==null)) candidates.push({child,c});
        }
        for (const d of differences.values()) {
            const match=candidates.find(({child,c})=>{
                const extra=child.coords(d);
                return extra!==null && generates([...c,extra],child.B.length);
            });
            assert(match,'missing child for an identified pair of lift vertices');
            parent.children.add(match.child);
        }
    }
    const active=new Set(),closed=new Set();
    function close(node) {
        if (closed.has(node)) return;
        assert(!active.has(node),'certificate cycle');
        active.add(node);
        for (const child of node.children) close(child);
        active.delete(node);closed.add(node);
    }
    close(roots[0]);
    assert.equal(closed.size,rows.length,'unreachable records');
    console.log(`${filename}: ${order} vertices, ${edges.length} edges, ${rows.length} states, `+
        `${collisions} collision checks, lengths `+[...new Set(rows.map(r=>r.cycle.length))].sort((a,b)=>a-b).join(','));
}

assert(process.argv.length>2,'give one or more certificate paths');
for (const filename of process.argv.slice(2)) verify(filename);
