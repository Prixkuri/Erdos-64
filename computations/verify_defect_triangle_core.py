"""Classify the triangle at a missing port and check the Q boundary."""

from itertools import combinations, permutations
from verify_rooted_triangle_cores import adjacency, add_path, lengths


Q = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 5), (3, 6),
     (4, 5), (4, 7), (5, 8), (6, 7), (6, 10), (7, 11), (8, 9),
     (8, 12), (9, 10), (11, 12))
FORBIDDEN_TO_OTHER_DEFECT = {1, 3, 5, 7, 15}


def freeze(graph):
    return tuple(tuple(sorted(row)) for row in graph)


def fill_port(state, v):
    graph = [set(row) for row in state]
    assert lengths(graph, 0, v) & FORBIDDEN_TO_OTHER_DEFECT
    if len(graph[v]) == 3:
        # Its third edge was already added as part of a chosen six-cycle.
        return {state}
    assert len(graph[v]) == 2 and v != 0
    original = graph[v].copy()
    return {freeze(new) for end in original for new in
            add_path(graph, v, end, 5, lambda w: w != 0, first_forbidden=original)}


def is_rooted_q(state):
    if len(state) != 13:
        return False
    # The ordering of the first eight points is fixed up to reflection at the root.
    edges = [(i, j) for i, row in enumerate(state) for j in row if i < j]
    target = {tuple(sorted(e)) for e in Q}
    for prefix in (tuple(range(8)), (0, 2, 1, 4, 3, 5, 7, 6)):
        for rest in permutations(range(8, 13)):
            p = prefix + rest
            if {tuple(sorted((p[i], p[j]))) for i, j in edges} == target:
                return True
    return False


def classify():
    graph = adjacency(5, ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4)))
    initial = {freeze(g) for _ in add_path(graph, 3, 4, 2, lambda w: w >= 5)
               for g in add_path(graph, 3, 4, 3, lambda w: w >= 5)}
    assert sorted(map(len, initial)) == [7, 7, 8]
    for state in initial:
        if len(state) == 7:
            port = next(v for v in range(1, 7) if len(state[v]) == 2)
            assert not fill_port(state, port)
            continue
        states = {state}
        counts = [1]
        for v in (5, 6, 7):
            states = {new for old in states for new in fill_port(old, v)}
            counts.append(len(states))
        assert counts == [1, 2, 3, 4]
        assert sorted(map(len, states)) == [13, 13, 14, 14]
        for old in states:
            if len(old) == 13:
                assert is_rooted_q(old)
            else:
                free = {v for v in range(1, 14) if len(old[v]) == 2}
                centers = [v for v in free if len(free.intersection(old[v])) == 2]
                assert centers == [12]
                assert not fill_port(old, centers[0])
    return [7, 7, 8], [1, 2, 3, 4], [13, 13, 14, 14]


def check_boundary():
    ports = {9, 10, 11, 12}
    graph = adjacency(13, Q)
    assert all(5 in lengths(graph, 0, v) for v in ports)
    exceptions = set()
    for a, b in combinations(sorted(ports), 2):
        spec = lengths(graph, a, b)
        assert 6 in spec
        if b not in graph[a]:
            assert spec & {3, 7}
        for inner in spec & {1, 2, 3}:
            if inner == 1:
                assert (a, b) in ((9, 10), (11, 12))
            elif inner + 2 not in spec:
                exceptions.add((a, b, inner))
    assert exceptions == {(9, 12, 2), (10, 11, 3)}
    for a, b, inner in exceptions:
        outside = [a, *range(13, 18-inner), b]
        assert len(outside) - 1 == 6-inner
        graph = adjacency(18-inner, Q + tuple(zip(outside, outside[1:])))
        for v in ports - {a, b}:
            assert not fill_port(freeze(graph), v)
    for path in ((9, 8, 5, 3, 6, 10), (12, 8, 5, 4, 7, 11)):
        assert all(tuple(sorted(e)) in Q for e in zip(path, path[1:]))
        assert not ports.intersection(path[1:-1])
    return sorted(exceptions)


if __name__ == '__main__':
    print('Initial sizes, eight-point levels, candidate sizes:', classify())
    print('Excluded boundary cases:', check_boundary())
