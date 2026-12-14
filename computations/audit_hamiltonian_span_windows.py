"""Independent CNF checks for a circular Hamiltonian two-span window.

Arguments are circumference, first span, second span, window order.
The solver learns a clause only from a concrete forbidden cycle in a full
matching assignment. No external packages are required.
"""

from itertools import combinations
from sys import argv


def solve(clauses, total):
    def branch(values):
        while True:
            changed = False
            best = None
            for clause in clauses:
                undetermined = []
                for literal in clause:
                    val = values[abs(literal)]
                    if val == 0:
                        undetermined.append(literal)
                    elif val == (1 if literal > 0 else -1):
                        break
                else:
                    if not undetermined:
                        return None
                    if len(undetermined) == 1:
                        literal = undetermined[0]
                        values[abs(literal)] = 1 if literal > 0 else -1
                        changed = True
                    elif best is None or len(undetermined) < len(best):
                        best = undetermined
            if not changed:
                break
        if best is None:
            return values
        literal = best[0]
        for val in (1 if literal > 0 else -1, -1 if literal > 0 else 1):
            copy = values.copy()
            copy[abs(literal)] = val
            result = branch(copy)
            if result is not None:
                return result
        return None

    return branch([0] * (total + 1))


def audit(n, a, e, count):
    if not (2 <= a <= e <= n // 2 and n % 2 == 0 and count >= 1):
        raise ValueError('expected even n and 2 <= a <= e <= n/2')
    count = min(count, n)
    central = set(range(count))
    shifts = {0, a, -a, e, -e}
    lines = {tuple(sorted(((i + s) % n, (i + 1 + s) % n)))
             for s in shifts for i in range(count - 1)}
    if count == n:
        lines.add((0, n - 1))
    chords = sorted({tuple(sorted((i, (i + s) % n)))
                     for i in central for s in shifts if s != 0})
    incident = {}
    for index, (u, v) in enumerate(chords, 1):
        incident.setdefault(u, []).append(index)
        incident.setdefault(v, []).append(index)
    clauses = [incident[v] for v in sorted(central)]
    clauses += [(-i, -j) for row in incident.values()
                for i, j in combinations(row, 2)]
    vertex_id = {v: i for i, v in enumerate(sorted(incident))}
    for u, v in lines:
        for x in (u, v):
            if x not in vertex_id:
                vertex_id[x] = len(vertex_id)
    models = learned = 0
    while True:
        model = solve(clauses, len(chords))
        if model is None:
            return 'UNSAT', models, learned
        models += 1
        graph = [[] for _ in vertex_id]
        def connect(u, v, index):
            u = vertex_id[u]
            v = vertex_id[v]
            graph[u].append((v, index))
            graph[v].append((u, index))
        for u, v in lines:
            connect(u, v, 0)
        for i, (u, v) in enumerate(chords, 1):
            if model[i] == 1:
                connect(u, v, i)
        found = set()
        for cutoff in (8, 16, 32):
            for start in range(len(graph)):
                route = []
                def visit(v, seen, depth):
                    for w, tag in graph[v]:
                        if w == start and depth in (4, 8, 16, 32):
                            found.add(tuple(sorted(-x for x in [*route, tag] if x)))
                        elif depth < cutoff and w > start and not (seen >> w & 1):
                            route.append(tag)
                            visit(w, seen | 1 << w, depth + 1)
                            route.pop()
                visit(start, 1 << start, 1)
            if found:
                break
        if not found:
            return 'SAT', models, learned
        clauses.extend(sorted(found))
        learned += len(found)


if __name__ == '__main__':
    params = tuple(map(int, argv[1:]))
    print(params, *audit(*params))
