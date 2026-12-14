"""Check the small cyclic quotients with two coincident matching labels."""

from collections import Counter, defaultdict
from itertools import combinations

from abelian_quotients import echelon, normal, voltages, witness


def neighbors(n, d, twist, vertex):
    row, column, side = vertex
    step = 1 - 2 * side
    carry, next_row = divmod(row + step, n)
    return ((row, column, 1 - side),
            (row, (column + step * row) % d, 1 - side),
            (next_row, (column + carry * twist) % d, 1 - side))


def theta(n, d, twist):
    graph = {(j, i, s): set(neighbors(n, d, twist, (j, i, s)))
             for j in range(n) for i in range(d) for s in (0, 1)}
    for length in (2, 4, 8, 16):
        if 3 * length - 1 > len(graph):
            continue
        for root in ((j, 0, s) for j in range(n) for s in (0, 1)):
            if len(graph[root]) < 3:
                continue
            buckets = defaultdict(lambda: defaultdict(list))
            pending = [(root, first) for first in sorted(graph[root])]
            while pending:
                path = pending.pop()
                end = path[-1]
                if len(path) <= length:
                    pending.extend(path + (v,) for v in sorted(graph[end]) if v not in path)
                    continue
                interior = set(path[1:-1])
                by_first = buckets[end]
                left, right = sorted(graph[root] - {path[1]})
                for p, inside_p in by_first[left]:
                    if interior & inside_p:
                        continue
                    for q, inside_q in by_first[right]:
                        if (interior | inside_p) & inside_q:
                            continue
                        paths = (p, q, path)
                        assert all(route[0] == root and route[-1] == end and
                                   len(route) == length + 1 for route in paths)
                        assert all(v in graph[u] for route in paths
                                   for u, v in zip(route, route[1:]))
                        assert len(set().union(*paths)) == 3 * length - 1
                        return length
                by_first[path[1]].append((path, interior))
    raise ValueError(f"No theta for {(n, d, twist)}")


def abelian_cover_certificate(n, d, open_strip=False):
    def number(vertex):
        j, i, side = vertex
        return 2 * (d * j + i) + side

    edges = []
    for j in range(n):
        for i in range(d):
            left = (j, i, 0)
            for right in neighbors(n, d, 0, left):
                if not open_strip or right[0] >= j:
                    edges.append((number(left), number(right)))
    rows, zero = voltages(edges)
    pending = [()]
    seen = set()
    choices = Counter()
    collisions = 0
    while pending:
        basis = pending.pop()
        if basis in seen:
            continue
        seen.add(basis)
        if any(len({(v, normal(x, basis)) for v, x in row}) < len(row) for row in rows):
            choices['parallel'] += 1
            continue
        cycle = witness(rows, zero, basis, (4, 8, 16, 32))
        assert len(cycle) in (4, 8, 16, 32) and len(set(cycle)) == len(cycle)
        for (u, x), (v, y) in zip(cycle, cycle[1:] + cycle[:1]):
            assert any(w == v and normal(tuple(a+b for a,b in zip(x, step)), basis) == y
                       for w, step in rows[u])
        choices[len(cycle)] += 1
        for (u, x), (v, y) in combinations(cycle, 2):
            if u == v:
                difference = tuple(a-b for a,b in zip(x, y))
                assert any(normal(difference, basis))
                pending.append(echelon(basis + (difference,)))
                collisions += 1
    return len(seen), choices, collisions


if __name__ == '__main__':
    arms = Counter()
    for n in range(2, 15):
        for d in range(3, n + 1):
            if n % d == 0:
                for twist in range(d):
                    if (n, d, twist) != (3, 3, 0):
                        arms[theta(n, d, twist)] += 1
    print('theta lengths', sorted(arms.items()))
    print('two open rows', abelian_cover_certificate(2, 2, open_strip=True))
    print('three periodic rows', abelian_cover_certificate(3, 3))
