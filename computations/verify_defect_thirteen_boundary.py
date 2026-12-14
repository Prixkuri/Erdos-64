"""Check the boundary spectra and the two exceptional crossings of the Q core."""

from itertools import combinations

from verify_rooted_triangle_cores import FORBIDDEN, add_path, adjacency, lengths


EDGES = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 5), (3, 6),
         (4, 5), (4, 7), (5, 8), (6, 7), (6, 10), (7, 11), (8, 9),
         (8, 12), (9, 10), (11, 12))
PORTS = {9, 10, 11, 12}


def check():
    assert tuple(FORBIDDEN) == (4, 8, 16)
    graph = adjacency(13, EDGES)
    assert {v for v, row in enumerate(graph) if len(row) < 3} == PORTS | {0}
    for v in range(1, 13):
        spectrum = lengths(graph, 0, v)
        assert {1, 3, 5, 7, 15} & spectrum
        if v in PORTS:
            assert set(range(5, 13)) <= spectrum

    exceptions = []
    for a, b in combinations(sorted(PORTS), 2):
        spectrum = lengths(graph, a, b)
        assert 6 in spectrum
        if b not in graph[a]:
            assert {3, 7} & spectrum
        for length in (2, 3):
            if length in spectrum and length + 2 not in spectrum:
                exceptions.append((a, b, length))
    assert exceptions == [(9, 12, 2), (10, 11, 3)]

    for path in ((9, 8, 5, 3, 6, 10), (12, 8, 5, 4, 7, 11)):
        assert len(set(path)) == 6 and not PORTS.intersection(path[1:-1])
        assert path[-1] in graph[path[0]]
        assert all(v in graph[u] for u, v in zip(path, path[1:]))

    for a, b, length in exceptions:
        fresh = list(range(13, 13 + 5 - length))
        walk = [a, *fresh, b]
        extended = adjacency(13 + len(fresh), EDGES + tuple(zip(walk, walk[1:])))
        for port in sorted(PORTS - {a, b}):
            neighbors = extended[port].copy()
            count = sum(1 for end in neighbors for _ in
                        add_path(extended, port, end, 5, lambda _: True,
                                 first_forbidden=neighbors))
            assert count == 0
            print(f"Interior {a}-{b} of length {length}, port {port}: {count} completions")


if __name__ == "__main__":
    check()
