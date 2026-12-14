"""Verify the subgroups of Heis(Z) with planar projection of index at most 9."""

from collections import Counter
from itertools import product


def schreier_graph(d, e, r, m, u, v):
    # Left cosets. The subgroup lifts (d,0), (r,e) to heights u, v.
    def reduce_coset(x, y, z):
        k = -(y // e)
        z += k * v + (k * (k - 1) // 2) * r * e + k * r * y
        x, y = x + k * r, y + k * e
        k = -(x // d)
        z += k * u + k * d * y
        x += k * d
        return (x * e + y) * m + z % m

    sheets = d * e * m
    graph = [[] for _ in range(2 * sheets)]
    for x, y, z in product(range(d), range(e), range(m)):
        i = reduce_coset(x, y, z)
        assert i == (x * e + y) * m + z
        # Right multiplication by 1, a=(1,0,0), b=(0,1,0).
        targets = (i, reduce_coset(x + 1, y, z), reduce_coset(x, y + 1, z + x))
        if len(set(targets)) < 3:
            return None
        for j in targets:
            graph[i].append(sheets + j)
            graph[sheets + j].append(i)
    assert all(len(set(row)) == 3 for row in graph)
    return graph


def has_cycle(graph, length):
    # The least vertex on a cycle fixes its starting point.
    def extend(v, depth):
        if depth == length:
            return root in graph[v]
        for w in graph[v]:
            if w > root and w not in seen:
                seen.add(w)
                if extend(w, depth + 1):
                    return True
                seen.remove(w)
        return False

    for root in range(len(graph) // 2):
        seen = {root}
        if extend(root, 1):
            return True
    return False


def main():
    counts = Counter()
    for index in range(1, 10):
        divisors = [d for d in range(1, index + 1) if index % d == 0]
        for d, m in product(divisors, repeat=2):
            for r, u, v in product(range(d), range(m), range(m)):
                parameters = d, index // d, r, m, u, v
                graph = schreier_graph(*parameters)
                if graph is None:
                    counts["parallel"] += 1
                    continue
                for length in (4, 8, 16):
                    if has_cycle(graph, length):
                        counts[length] += 1
                        break
                else:
                    raise AssertionError(parameters)
    print(dict(counts))
    print("Subgroups checked:", sum(counts.values()))


if __name__ == "__main__":
    main()
