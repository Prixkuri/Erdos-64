"""Classify the rooted triangle and check its boundary in a cubic hexagon cover."""

from itertools import combinations, permutations, product

from diameter_cycles import FORBIDDEN, forbidden_after_edge


BASE = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5))
PAIRS = ((0, 1), (0, 2), (1, 2))
CORES = {
    7: BASE + ((3, 6), (4, 6), (5, 6)),
    10: BASE + ((3, 6), (3, 7), (4, 6), (4, 8), (5, 9), (6, 9), (7, 8)),
    12: BASE + ((3, 6), (3, 7), (4, 8), (4, 9), (5, 10), (5, 11),
                (6, 8), (7, 10), (9, 11)),
}


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    return graph


def coverage(pair, length):
    a, b = PAIRS[pair]
    triangle_edges = {pair} if length == 3 else set(range(3)) - {pair}
    return triangle_edges | {3 + a, 3 + b}


def covers_root(options):
    return len(set().union(*(coverage(*x) for x in options))) == 6


def minimal_covers():
    options = [(pair, length) for pair in range(3) for length in (2, 3)]
    for size in range(len(options) + 1):
        for choices in combinations(options, size):
            chosen = set(choices)
            if covers_root(chosen) and all(not covers_root(chosen - {x}) for x in chosen):
                yield choices


def add_path(graph, start, end, length, allowed_old, first_forbidden=()):
    """Internal vertices are distinct allowed old vertices or freshly numbered ones."""
    def visit(path):
        v = path[-1]
        if len(path) == length + 1:
            yield graph
            return
        choices = (end,) if len(path) == length else range(len(graph) + 1)
        for w in choices:
            if w in path or (len(path) == 1 and w in first_forbidden):
                continue
            fresh = w == len(graph)
            if len(path) != length and not fresh and (w == end or not allowed_old(w)):
                continue
            add = fresh or w not in graph[v]
            if add:
                if len(graph[v]) == 3 or (not fresh and (len(graph[w]) == 3
                                                         or forbidden_after_edge(graph, v, w))):
                    continue
                if fresh:
                    graph.append(set())
                graph[v].add(w)
                graph[w].add(v)
            yield from visit(path + (w,))
            if add:
                graph[v].remove(w)
                graph[w].remove(v)
                if fresh:
                    graph.pop()
    yield from visit((start,))


def canonical(graph):
    edges = [(i, j) for i, row in enumerate(graph) for j in row if i < j]
    def keys():
        for top in permutations(range(3)):
            for rest in permutations(range(6, len(graph))):
                relabel = top + tuple(v + 3 for v in top) + rest
                yield tuple(sorted(tuple(sorted((relabel[i], relabel[j]))) for i, j in edges))
    return min(keys())


def classify():
    graph = adjacency(6, BASE)
    def realize(remaining):
        if not remaining:
            yield canonical(graph)
            return
        pair, length = remaining[0]
        a, b = PAIRS[pair]
        for _ in add_path(graph, a + 3, b + 3, length, lambda w: w >= 6):
            yield from realize(remaining[1:])
    choices = list(minimal_covers())
    assert len(choices) == 10
    actual = {key for cover in choices for key in realize(cover)}
    assert actual == {canonical(adjacency(n, edges)) for n, edges in CORES.items()}
    return len(choices), len(actual)


def lengths(graph, start, end):
    def paths(v, used):
        if v == end:
            yield len(used) - 1
        else:
            for w in graph[v] - used:
                yield from paths(w, used | {w})
    return set(paths(start, {start}))


def check_boundary():
    for n, edges in CORES.items():
        graph = adjacency(n, edges)
        ports = [v for v in range(n) if len(graph[v]) == 2]
        for a, b in combinations(ports, 2):
            spec = lengths(graph, a, b)
            assert 6 in spec
            if b not in graph[a]:
                assert {3, 7} & spec
            else:
                assert 2 not in spec
            if n == 7:
                assert spec == set(range(2, 7))
            elif b not in graph[a]:
                assert 3 not in spec or 5 in spec
                if 2 in spec:
                    assert n == 12 and bool(graph[a] & graph[b] & {3, 4, 5})

    # After the corner hexagon at port pair 6,7, port 8 still needs a hexagon
    # through its third edge. Enumerate such a cycle starting with that edge.
    graph = adjacency(15, CORES[12] + ((6, 12), (12, 13), (13, 14), (14, 7)))
    old_neighbors = graph[8].copy()
    count = sum(1 for end in old_neighbors for _ in
                add_path(graph, 8, end, 5, lambda w: True, first_forbidden=old_neighbors))
    assert count == 0
    return count


def check_gluings():
    bypasses = {
        10: ((5, 2, 0, 3, 6, 9), (7, 3, 0, 1, 4, 8)),
        12: ((6, 3, 0, 1, 4, 8), (7, 3, 0, 2, 5, 10), (9, 4, 1, 2, 5, 11)),
    }
    interfaces = {}
    for n, paths in bypasses.items():
        graph = adjacency(n, CORES[n])
        ports = {v for v in range(n) if len(graph[v]) == 2}
        interfaces[n] = [(p[0], p[-1]) for p in paths]
        assert {v for edge in interfaces[n] for v in edge} == ports
        for path in paths:
            assert len(path) == len(set(path)) == 6
            assert not ports.intersection(path[1:-1])
            assert path[-1] in graph[path[0]]
            assert all(v in graph[u] for u, v in zip(path, path[1:]))

    def forbidden_cycle(graph):
        for start in range(len(graph)):
            stack = [(start, {start})]
            while stack:
                v, used = stack.pop()
                if len(used) in (8, 16) and start in graph[v]:
                    return True
                if len(used) < 16:
                    stack.extend((w, used | {w}) for w in graph[v] - used if w > start)
        return False

    counts = {}
    for left, right in ((10, 10), (10, 12), (12, 12)):
        for size in range(2, min(len(interfaces[left]), len(interfaces[right])) + 1):
            count = 0
            for le in combinations(interfaces[left], size):
                for re in permutations(interfaces[right], size):
                    for flips in product((False, True), repeat=size):
                        mapping = list(range(left, left + right))
                        for (a, b), (u, v), flip in zip(le, re, flips):
                            mapping[u], mapping[v] = (b, a) if flip else (a, b)
                        arcs = CORES[left] + tuple((mapping[u], mapping[v]) for u, v in CORES[right])
                        assert forbidden_cycle(adjacency(left + right, arcs))
                        count += 1
            counts[left, right, size] = count
    assert list(counts.values()) == [8, 24, 72, 48]
    return counts


if __name__ == '__main__':
    assert tuple(FORBIDDEN) == (4, 8, 16)
    print('Minimal covers and rooted core types:', classify())
    print('Boundary tests passed. Compatible cycles at port 8:', check_boundary())
    print('Multiple-interface identifications excluded:', check_gluings())
