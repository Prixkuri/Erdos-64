"""Check all port paths and all terminal routings of the 12-vertex prism anchor."""

from itertools import product


BITS = tuple(product(range(2), repeat=2))


def prism_routes(avoid_third):
    graph = [set() for _ in range(12)]
    for i in range(3):
        j = (i + 1) % 3
        for x, y in ((i, j), (i, 3 + i), (3 + i, 6 + 2*i),
                     (6 + 2*i, 7 + 2*i), (7 + 2*i, 3 + j)):
            graph[x].add(y)
            graph[y].add(x)

    result = {}
    for left, right in BITS:
        start, stop = (7, 6)[left], (8, 9)[right]
        forbidden = {6, 7, 8, 9} - {start, stop}
        if avoid_third:
            forbidden.update((10, 11))

        def visit(x, used):
            if x == stop:
                return {len(used) - 1}
            return set().union(*(visit(y, used | {y}) for y in graph[x] - used - forbidden))

        result[left, right] = visit(start, {start})
    return result


if __name__ == "__main__":
    full = prism_routes(False)
    short = prism_routes(True)
    assert short == {p: ({2} if p == (0, 0) else {5, 6}) for p in BITS}
    assert full == {p: (short[p] if p[0] == p[1] else {5, 6, 8, 9}) for p in BITS}
    hexagon = {(0, 0): {1}, (1, 1): {3}}
    theta = {(i, j): {2 + 3*(i ^ j)} for i, j in BITS}
    for name, routes, last in (("H", hexagon, 13), ("T", theta, 16), ("D", full, 20)):
        all_boundaries = []
        for u, twist, v in product(range(2), repeat=3):
            reachable = {
                a + b + (u ^ i) + (j ^ twist ^ k) + (l ^ v)
                for (i, j), first in full.items() for a in first
                for (k, l), second in routes.items() for b in second
            }
            all_boundaries.append(reachable)
        common = set.intersection(*all_boundaries)
        assert common == set(range(8, last + 1))
        for twist1, twist2 in BITS:
            digon = {
                a + b + (j ^ twist1 ^ k) + (l ^ twist2 ^ i)
                for (i, j), first in short.items() for a in first
                for (k, l), second in routes.items() for b in second
            }
            assert 8 in digon
        print(f"D-{name}: common lengths 8 through {last}; all four digon twists give 8.")
    ten = {(i, j): ({4, 5, 6, 7} if j == 0 else {3, 6, 7}) for i, j in BITS}
    for routes in (ten, {(i, j): ten[j, i] for i, j in BITS}):
        all_twists = []
        for twist1, twist2 in BITS:
            all_twists.append({
                a + b + (j ^ twist1 ^ k) + (l ^ twist2 ^ i)
                for (i, j), first in short.items() for a in first
                for (k, l), second in routes.items() for b in second
            })
        assert set(range(6, 16)) <= set.intersection(*all_twists)
    print("D-P: both orientations and all four digon twists give 6 through 15.")
