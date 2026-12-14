// Run with Node.js. Each case fixes the matching among the six neighbours of the hub.
import assert from "node:assert/strict";

const HUB = 6;
const FORBIDDEN_PATH = new Set([3, 7, 15, 31]);
const THRESHOLDS = [[2, 5, 7], [3, 5, 6], [3, 4, 7], [1, 7, 8]];

function verify(matching) {
    const graph = Array.from({length: 7}, () => []);
    const outside = new Map();

    function join(u, v) {
        graph[u].push(v);
        graph[v].push(u);
    }

    for (let i = 0; i < 6; i++) join(HUB, i);
    for (const i of matching) {
        const j = (i + 1) % 6;
        join(i, j);
        for (const end of [i, j]) {
            outside.set(end, graph.length);
            graph.push([]);
            join(end, outside.get(end));
        }
    }

    // A new edge uv closes a forbidden cycle precisely in the following case.
    function closesForbidden(u, v) {
        const seen = new Set();
        function visit(x, length) {
            if (x === v) return FORBIDDEN_PATH.has(length);
            if (length === 31) return false;
            seen.add(x);
            const found = graph[x].some(y => !seen.has(y) && visit(y, length + 1));
            seen.delete(x);
            return found;
        }
        return visit(u, 0);
    }

    const triples = [];
    for (const i of matching) {
        const j = (i + 1) % 6;
        const a = outside.get(i), b = outside.get(j);
        for (const k of [(i + 5) % 6, (i + 2) % 6]) {
            triples.push([[a,k], [b,k], [a,b]].map(([u,v]) =>
                ({u, v, maximum: 6, deleted: [i,j], cut: [k]})));
        }
    }
    for (let i = 0; i < 6; i++) {
        const p = [i, (i+1) % 6, (i+2) % 6];
        const adjacent = p.some(u => p.some(v => graph[u].includes(v)));
        triples.push([[p[0],p[1]], [p[0],p[2]], [p[1],p[2]]].map(([u,v]) =>
            ({u, v, maximum: adjacent ? 7 : 6, deleted: [], cut: p})));
    }

    function permitted(u, v, rule) {
        return !rule.deleted.includes(v) &&
            !(u === HUB && rule.cut.includes(v)) && !(v === HUB && rule.cut.includes(u));
    }

    function distance(rule) {
        const queue = [rule.u];
        const dist = Array(graph.length).fill(Infinity);
        dist[rule.u] = 0;
        for (let i = 0; i < queue.length; i++) {
            const u = queue[i];
            if (u === rule.v) break;
            for (const v of graph[u]) {
                if (dist[v] === Infinity && permitted(u, v, rule)) {
                    dist[v] = dist[u] + 1;
                    queue.push(v);
                }
            }
        }
        return dist[rule.v];
    }

    function requiredRoutes() {
        for (const triple of triples) {
            for (const rule of triple) {
                if (distance(rule) > rule.maximum) return [rule];
            }
        }
        for (const triple of triples) {
            const ranked = triple.map(rule => ({rule, dist: distance(rule)}))
                .sort((a,b) => a.dist - b.dist);
            const bound = THRESHOLDS.find(t => ranked.every((r,i) => r.dist >= t[i]));
            if (bound) {
                // A completed counterexample must shorten at least one of these pairs.
                return ranked.map(({rule}, i) => ({...rule, maximum: bound[i]-1}))
                    .filter(rule => rule.maximum > 0);
            }
        }
        return [];
    }

    function permitsPlaneCompletion() {
        const rotation = graph.map(row => [...row]);
        rotation[HUB] = [0, 1, 2, 3, 4, 5];
        const freeRotations = graph.map((row, u) => u)
            .filter(u => u !== HUB && graph[u].length === 3);
        const vertices = graph.length;
        const edges = graph.reduce((total, row) => total + row.length, 0) / 2;

        function checkRotation() {
            // Trace faces of the orientable cellular embedding for this rotation system.
            const used = new Set(), faces = [];
            for (let u = 0; u < vertices; u++) {
                for (const v of rotation[u]) {
                    let x = u, y = v;
                    if (used.has(x*vertices + y)) continue;
                    const face = new Set();
                    while (!used.has(x*vertices + y)) {
                        used.add(x*vertices + y);
                        face.add(x);
                        const row = rotation[y];
                        const next = row[(row.indexOf(x) + 1) % row.length];
                        x = y;
                        y = next;
                    }
                    faces.push([...face]);
                }
            }
            if (vertices - edges + faces.length !== 2) return false;

            // With at most two available boundary vertices, a new interior
            // component would attach at a cut of order at most two.
            const canGrow = new Set();
            for (const face of faces) {
                const available = face.filter(u => u !== HUB && graph[u].length < 3);
                if (available.length >= 3) {
                    for (const u of available) canGrow.add(u);
                } else if (available.length === 2) {
                    const [u,v] = available;
                    if (!graph[u].includes(v) && !(u < 6 && v < 6) && !closesForbidden(u,v)) {
                        canGrow.add(u);
                        canGrow.add(v);
                    }
                }
            }
            return graph.every((row,u) => row.length >= 3 || canGrow.has(u));
        }

        function orient(i) {
            if (i === freeRotations.length) return checkRotation();
            if (orient(i+1)) return true;
            const row = rotation[freeRotations[i]];
            row.reverse();
            const accepted = orient(i+1);
            row.reverse();
            return accepted;
        }
        return orient(0);
    }

    const levels = [];
    let completeCores = 0, survivors = 0, maxVertices = graph.length;
    function search(depth) {
        levels[depth] = (levels[depth] ?? 0) + 1;
        maxVertices = Math.max(graph.length, maxVertices);
        const routes = requiredRoutes();
        if (!routes.length) {
            completeCores++;
            if (permitsPlaneCompletion()) survivors++;
            return;
        }
        for (const rule of routes) {
            const path = [rule.u];
            function walk(u) {
                if (u === rule.v) {
                    search(depth + 1);
                    return;
                }
                const length = path.length - 1;
                if (length === rule.maximum) return;
                function step(v) {
                    path.push(v);
                    walk(v);
                    path.pop();
                }
                for (const v of graph[u]) {
                    if (permitted(u,v,rule) && !path.includes(v)) step(v);
                }
                if (graph[u].length >= 3) return;
                const fresh = graph.length;
                for (let v = 0; v <= fresh; v++) {
                    if (v !== rule.v && length === rule.maximum - 1) continue;
                    if (path.includes(v) || !permitted(u,v,rule) || (u < 6 && v < 6)) continue;
                    if (v < fresh &&
                        (graph[v].length >= 3 || graph[u].includes(v) || closesForbidden(u,v))) continue;
                    if (v === fresh) graph.push([]);
                    join(u,v);
                    step(v);
                    graph[u].pop();
                    graph[v].pop();
                    if (v === fresh) graph.pop();
                }
            }
            walk(rule.u);
        }
    }
    search(0);
    return {levels, completeCores, survivors, maxVertices};
}

for (const [matching, expected] of [
    [[0], 7340], [[0,2], 4243], [[0,3], 2638], [[0,2,4], 640],
]) {
    const result = verify(matching);
    console.log(JSON.stringify({matching, ...result}));
    assert.equal(result.levels.reduce((a,b) => a+b, 0), expected);
    assert.equal(result.survivors, 0);
}
