"""Check small triangle-free rank-four blocks in ../docs/notes/short-cycle-packing.zh.md."""

from itertools import combinations, combinations_with_replacement, permutations


def cubic_kernels(edges=(), degree=(0,) * 6):
    """Choose all remaining neighbors of the first unfinished branch vertex."""
    if min(degree) == 3:
        yield edges
        return
    u = next(v for v in range(6) if degree[v] < 3)
    for neighbors in combinations_with_replacement(range(u + 1, 6), 3 - degree[u]):
        updated = list(degree)
        updated[u] = 3
        for v in neighbors:
            updated[v] += 1
        if max(updated) > 3 or any(neighbors.count(v) > 2 for v in neighbors):
            continue
        yield from cubic_kernels(edges + tuple((u, v) for v in neighbors), tuple(updated))


def is_connected(vertices, edges):
    seen = {next(iter(vertices))}
    while True:
        before = len(seen)
        for u, v in edges:
            if u in seen or v in seen:
                seen.update((u, v))
        if len(seen) == before:
            return seen == vertices


def simple_cycles(edges):
    cycles = []
    for size in range(2, 7):
        for indices in combinations(range(9), size):
            chosen = [edges[i] for i in indices]
            ends = [v for edge in chosen for v in edge]
            vertices = set(ends)
            if all(ends.count(v) == 2 for v in vertices) and is_connected(vertices, chosen):
                cycles.append(indices)
    return cycles


def branch_lengths(edge_sum):
    for cuts in combinations(range(1, edge_sum), 8):
        ends = (0, *cuts, edge_sum)
        yield tuple(y - x for x, y in zip(ends, ends[1:]))


def check():
    known = set()
    counts = []
    for edges in cubic_kernels():
        if edges in known:
            continue
        if any(not is_connected(set(range(6)) - {v}, [e for e in edges if v not in e])
               for v in range(6)):
            continue
        for p in permutations(range(6)):
            known.add(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in edges)))
        cycles = simple_cycles(edges)
        vertex_pairs = [set(pair) for pair in combinations(range(6), 2)]
        hits_all_cycles = any(all(any(pair.intersection(edges[i]) for i in c) for c in cycles)
                              for pair in vertex_pairs)
        candidates = 0
        for vertices in range(6, 13):
            for lengths in branch_lengths(vertices + 3):
                cycle_lengths = [sum(lengths[i] for i in c) for c in cycles]
                if min(cycle_lengths) < 5 or 8 in cycle_lengths:
                    continue
                assert vertices == 12 and hits_all_cycles
                candidates += 1
        counts.append(candidates)
    assert sorted(counts) == [0, 0, 4, 54, 78]
    print("Five kernels; admissible weighted blocks through order 12:", sorted(counts))


if __name__ == "__main__":
    check()
