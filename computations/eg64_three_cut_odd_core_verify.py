"""Check the boundary configurations of a pentagon in a three-edge-cut shore."""

from itertools import combinations, permutations


def cycle_edges(start, size):
    return [(start + i, start + (i + 1) % size) for i in range(size)]


def adjacency(order, edges):
    graph = [[] for _ in range(order)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    return graph


def path_lengths(graph, start, end):
    def walk(u, seen):
        if u == end:
            yield len(seen) - 1
        else:
            for v in graph[u]:
                if v not in seen:
                    yield from walk(v, seen | {v})

    return set(walk(start, {start}))


def has_power_cycle(graph):
    def walk(start, u, seen):
        for v in graph[u]:
            if v == start and len(seen) in (4, 8, 16):
                return True
            if v > start and v not in seen and walk(start, v, seen | {v}):
                return True
        return False

    return any(walk(s, s, {s}) for s in range(len(graph)))


def check(face, twigs, spokes):
    outer = face + twigs
    base = cycle_edges(0, face) + cycle_edges(outer, 5)
    # With two outside vertices the first attaches to 0 by rotation.
    # The second can attach to a different face vertex or to the first.
    forests = [[]] if twigs == 0 else [
        [(0, face), (x, face + 1)] for x in range(1, face + 1)
    ]
    count = 0
    survivors = []
    for forest in forests:
        for corners in combinations(range(5), spokes):
            for roots in permutations(range(outer), spokes):
                if twigs == 0 and roots[0] != 0:
                    continue
                edges = base + forest + [(outer + u, v) for u, v in zip(corners, roots)]
                graph = adjacency(outer + 5, edges)
                if any(len(neighbors) not in (2, 3) for neighbors in graph):
                    continue
                count += 1
                if not has_power_cycle(graph):
                    survivors.append(roots)
                    for u, v in combinations(range(1, 10, 2), 2):
                        lengths = path_lengths(graph, u, v)
                        assert all(any(p - d in lengths for p in (4, 8, 16))
                                   for d in (1, 2, 3, 4))
    return count, survivors


if __name__ == "__main__":
    for face, twigs, spokes in [(6, 0, 4), (6, 2, 5), (6, 0, 5), (10, 0, 5)]:
        count, survivors = check(face, twigs, spokes)
        expected = [(0, 4, 8, 2, 6), (0, 6, 2, 8, 4)] if face == 10 else []
        assert survivors == expected
        print(f"face={face} twigs={twigs} spokes={spokes}: {count} layouts, {survivors}")
