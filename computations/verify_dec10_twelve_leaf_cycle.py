"""Check the only small even circle needing a finite case split."""
from itertools import combinations, product


def partial_matching(vertices):
    if not vertices:
        yield []
        return
    a, *rest = vertices
    for parts in partial_matching(rest):
        yield [(a,)] + parts
    for b in rest:
        for parts in partial_matching([v for v in rest if v != b]):
            yield [(a, b)] + parts


def count():
    triples = [tuple(range(r, 12, 4)) for r in range(4)]
    total = survives = verified = 0
    for single in product(*triples):
        forced = [tuple(v for v in tri if v not in single) for tri in triples]
        for major in product(range(2), repeat=4):
            side = [major[v % 4] ^ (v in single) for v in range(12)]
            for extra in partial_matching(single):
                blocks = forced + extra
                if any(side[a] != side[b] for part in blocks for a, b in combinations(part, 2)):
                    continue
                total += 1
                if any((a-b) % 12 in (2, 6, 10) for part in blocks for a,b in combinations(part,2)):
                    continue
                survives += 1
                parent = {v: i for i, part in enumerate(blocks) for v in part}
                arcs = [[(s+j) % 12 for j in range(5)] for s in range(12) if side[s] != side[(s+4)%12]]
                assert any(set(a).isdisjoint(b) and
                           all(parent[x] != parent[y] for x in (a[0],a[-1]) for y in (b[0],b[-1]))
                           for a,b in combinations(arcs,2)), (single, major, extra)
                verified += 1
    return total,survives,verified


if __name__ == '__main__':
    result = count()
    assert result == (6156,4536,4536)
    print(result)
