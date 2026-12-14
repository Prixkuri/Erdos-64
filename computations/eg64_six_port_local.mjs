// Search unions of five short paths in a six-terminal disk.
// Node.js, no dependencies. Vertices 0..5 are the terminals and 6 is the hub.
const pairs = [[0,2],[1,3],[2,4],[3,5],[4,0]];
const stop = Number(process.argv[2] ?? pairs.length);
const graph = Array.from({length: 64}, () => []);
for (let i = 0; i < 6; i++) {
    graph[6].push(i);
    graph[i].push(6);
}
let order = 7;
const witnesses = [];
const counts = Array(pairs.length + 1).fill(0);
const visited = new Uint8Array(64);

function join(a,b) {
    graph[a].push(b);
    graph[b].push(a);
}

function separate(a,b) {
    graph[a].pop();
    graph[b].pop();
}

function wouldCloseForbidden(a,b) {
    function walk(u, length) {
        if (u === b) return length === 3 || length === 7;
        if (length >= 7) return false;
        visited[u] = 1;
        for (const v of graph[u]) {
            if (!visited[v] && walk(v,length+1)) {
                visited[u] = 0;
                return true;
            }
        }
        visited[u] = 0;
        return false;
    }
    return walk(a,0);
}

function alternate([a,b],[c,d]) {
    if (a>b) [a,b]=[b,a];
    if (a===c || a===d || b===c || b===d) return false;
    return (a<c && c<b) !== (a<d && d<b);
}

function meetsAlternatingPaths(path, stage) {
    for (let k=0; k<stage; k++) {
        if (alternate(pairs[stage], pairs[k]) &&
            !path.some(v => witnesses[k].includes(v))) return false;
    }
    return true;
}

function choose(stage) {
    counts[stage]++;
    if (stage===stop) {
        if (counts[stage]===1) console.log("first", stage, JSON.stringify(witnesses));
        return;
    }
    const [a,b]=pairs[stage];
    const path=[a];
    function extend() {
        const u=path.at(-1), length=path.length-1;
        if (u===b) {
            if (length<3 || !meetsAlternatingPaths(path,stage)) return;
            witnesses.push([...path]);
            choose(stage+1);
            witnesses.pop();
            return;
        }
        if (length===5) return;
        function step(v) {
            path.push(v);
            extend();
            path.pop();
        }
        // Internal terminals are impossible on paths of length at most five.
        for (const v of graph[u]) {
            if ((v===b || v>=7) && !path.includes(v)) step(v);
        }
        if (graph[u].length>=3) return;
        const limit=order;
        for (let v=0; v<=limit; v++) {
            if (v!==b && (v<7 || length===4)) continue;
            if (graph[v].length>=3 || graph[u].includes(v) || path.includes(v)) continue;
            if (v!==limit && wouldCloseForbidden(u,v)) continue;
            if (v===limit) order++;
            join(u,v);
            step(v);
            separate(u,v);
            if (v===limit) order--;
        }
    }
    extend();
}

choose(0);
console.log("nodes by depth",JSON.stringify(counts.slice(0,stop+1)));
if (stop === pairs.length && counts[stop] !== 0) throw Error("a compatible union survived");
