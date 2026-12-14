"""Check the 13-vertex Q with two edge interfaces and one internal degree-2 vertex."""

from itertools import product

from verify_prism_twelve_anchor import prism_routes


def q_routes():
    edges = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 5), (3, 6),
             (4, 5), (4, 7), (5, 8), (6, 7), (6, 10), (7, 11), (8, 9),
             (8, 12), (9, 10), (11, 12))
    graph = [set() for _ in range(13)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)

    result = {}
    for i, j in product(range(2), repeat=2):
        start, end = (9, 10)[i], (12, 11)[j]
        blocked = {9, 10, 11, 12} - {start, end}

        def visit(at, path):
            if at == end:
                yield len(path) - 1
                return
            for other in graph[at] - path - blocked:
                yield from visit(other, path | {other})

        result[i, j] = set(visit(start, {start}))
    return result


if __name__ == "__main__":
    Q = q_routes()
    assert Q == {(0, 0): {2}, (1, 1): {3, 6, 7, 8},
                 (0, 1): {5, 6, 8, 9, 10}, (1, 0): {5, 6, 8, 9, 10}}
    H = {(0, 0): {1}, (1, 1): {3}}
    T = {(i, j): {2 + 3*(i ^ j)} for i, j in product(range(2), repeat=2)}
    P = {(i, j): ({4, 5, 6, 7} if j == 0 else {3, 6, 7})
         for i, j in product(range(2), repeat=2)}
    reversed_p = {(j, i): values for (i, j), values in P.items()}
    for name, X, low, high in (
            ("H", H, 7, 14), ("T", T, 6, 17), ("D", prism_routes(False), 8, 21),
            ("Q", Q, 7, 22), ("P", P, 7, 20), ("reversed P", reversed_p, 6, 20)):
        terminal_sets = []
        for a, z, b in product(range(2), repeat=3):
            terminal_sets.append({
                p + q + (a ^ i) + (j ^ z ^ k) + (l ^ b)
                for (i, j), r in Q.items() for p in r
                for (k, l), s in X.items() for q in s
            })
        assert set.intersection(*terminal_sets) == set(range(low, high + 1))
        for z, w in product(range(2), repeat=2):
            assert any(p + q + (j ^ z ^ k) + (l ^ w ^ i) == 8
                       for (i, j), r in Q.items() for p in r
                       for (k, l), s in X.items() for q in s)
        print(f"Q-{name}: open intersection [{low},{high}]; all four digons give 8.")
