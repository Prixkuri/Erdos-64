"""Check the path-expansion expectations for K5 and the wheels on rims 5 and 6.

The two enumerations use different objects. One counts closed trails with
local generating functions. The other builds every distinct labelled
expansion up to path reversal and counts its unoriented simple cycles.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod


def adjacency(order, edges):
    rows = [[] for _ in range(order)]
    for i, (u, v) in enumerate(edges):
        rows[u].append((v, i))
        rows[v].append((u, i))
    return rows


@lru_cache(maxsize=None)
def local_polynomial(d, visits):
    locations = [min(d - 2, max(1, i - 1)) for i in range(1, d + 1)]
    denominator = comb(d, 2 * visits) * prod(range(1, 2 * visits, 2))
    counts = Counter()
    for slots in combinations(locations, 2 * visits):
        length = sum(b - a for a, b in zip(slots[::2], slots[1::2]))
        counts[length] += 1
    return {i: Fraction(c, denominator) for i, c in counts.items()}


def trail_expectations(order, edges):
    rows = adjacency(order, edges)
    totals = Counter()
    trails = 0

    def walk(v, used):
        nonlocal trails
        if v == root:
            # Do not stop here. A trail can return to this vertex several times.
            trails += 1
            polynomial = {used.bit_count(): Fraction(1)}
            for vertex, j in visits.items():
                if not j:
                    continue
                new = Counter()
                for i, a in polynomial.items():
                    for k, b in local_polynomial(len(rows[vertex]), j).items():
                        new[i + k] += a * b
                polynomial = new
            totals.update(polynomial)
        for w, i in rows[v]:
            if i > first and not (used >> i) & 1:
                visits[w] += 1
                walk(w, used | (1 << i))
                visits[w] -= 1

    # Fix rotation and reversal by starting with the least edge in one direction.
    for first, (root, end) in enumerate(edges):
        visits = Counter([end])
        walk(end, 1 << first)
    return trails, totals


def arrangements(row):
    ids = sorted(i for _, i in row)
    if len(ids) == 3:
        return [dict.fromkeys(ids, 0)]
    result = []
    for p in permutations(ids):
        # Each end gets an unordered pair. Compare the two pairs to orient the path.
        if p[0] > p[1] or p[-2] > p[-1] or p[0] > p[-2]:
            continue
        groups = [p[:2], *((i,) for i in p[2:-2]), p[-2:]]
        result.append({i: x for x, group in enumerate(groups) for i in group})
    return result


def simple_cycles(rows):
    counts = Counter()

    def extend(v, seen):
        for w, _ in rows[v]:
            if w == start and first < v:
                counts[seen.bit_count()] += 1
            elif w > start and not (seen >> w) & 1:
                extend(w, seen | (1 << w))

    for start, row in enumerate(rows):
        for first, _ in row:
            if first > start:
                extend(first, (1 << start) | (1 << first))
    return counts


def expanded_expectations(order, edges):
    rows = adjacency(order, edges)
    internal, offsets = [], []
    size = 0
    for row in rows:
        offsets.append(size)
        size += len(row) - 2
        internal.extend((i, i + 1) for i in range(offsets[-1], size - 1))
    totals = Counter()
    count = 0
    for placements in product(*(arrangements(row) for row in rows)):
        external = [(offsets[u] + placements[u][i], offsets[v] + placements[v][i])
                    for i, (u, v) in enumerate(edges)]
        cubic = adjacency(size, internal + external)
        assert all(len(row) == len({w for w, _ in row}) == 3 for row in cubic)
        totals.update(simple_cycles(cubic))
        count += 1
    return count, {k: Fraction(v, count) for k, v in totals.items()}


def wheel(rim):
    return [(i, (i + 1) % rim) for i in range(rim)] + [(i, rim) for i in range(rim)]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    cases = [
        ("K5", 5, list(combinations(range(5), 2)), (259, 243, Fraction(65, 27), Fraction(920, 81))),
        ("rim 5", 6, wheel(5), (41, 15, 3, Fraction(14, 3))),
        ("rim 6", 7, wheel(6), (107, 90, Fraction(14, 5), 12)),
    ]
    for name, order, edges, expected in cases:
        trails, predicted = trail_expectations(order, edges)
        count, actual = expanded_expectations(order, edges)
        assert dict(predicted) == actual, (name, predicted, actual)
        assert (trails, count, actual[4], actual[8]) == expected
        print(f"{name}: {trails} trails, {count} expansions, "
              f"E[N4]={actual[4]}, E[N8]={actual[8]}. All lengths agree.")


if __name__ == "__main__":
    main()

