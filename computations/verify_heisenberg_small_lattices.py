"""Dyadic cycles in three-matching Heisenberg Schreier graphs for [Z²:Λ] <= 9."""

from collections import defaultdict
from itertools import product


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def graph(d, e, r, m, u, v):
    # The central coordinate in g*h is z_g + z_h + x_g*y_h.
    def vertex(x, y, z):
        q, y0 = divmod(y, e)
        z += -q * v + r * e * q * (q + 1) // 2 - q * r * y
        h, x0 = divmod(x - q * r, d)
        z -= h * u + h * d * y0
        return (x0 * e + y0) * m + z % m

    size = d * e * m
    neighbors = [[] for _ in range(2 * size)]
    for x, y, z in product(range(d), range(e), range(m)):
        left = vertex(x, y, z)
        right = [left, vertex(x + 1, y, z), vertex(x, y + 1, z + x)]
        if len(set(right)) < 3:
            return None
        for k in right:
            neighbors[left].append(size + k)
            neighbors[size + k].append(left)
    assert all(len(set(row)) == 3 for row in neighbors)
    return neighbors


def has_cycle(neighbors, length):
    if length > len(neighbors):
        return False
    half = length // 2
    for s, row in enumerate(neighbors):
        paths = defaultdict(list)

        def extend(t, mask, remaining):
            if remaining == 0:
                internal = mask ^ (1 << s) ^ (1 << t)
                if any(not (internal & other) for other in paths[t]):
                    return True
                paths[t].append(internal)
                return False
            for w in neighbors[t]:
                if w > s and not (mask & (1 << w)):
                    if extend(w, mask | (1 << w), remaining - 1):
                        return True
            return False

        if any(t > s and extend(t, (1 << s) | (1 << t), half - 1) for t in row):
            return True
    return False


def main():
    histogram = defaultdict(int)
    conjugacy_histogram = defaultdict(int)
    witnesses = {}
    for n in range(1, 10):
        by_length = defaultdict(int)
        for d in divisors(n):
            e = n // d
            for r, m in product(range(d), divisors(n)):
                remaining = set(product(range(m), repeat=2))
                while remaining:
                    u, v = min(remaining)
                    orbit = {((u - d * b) % m, (v + e * a - r * b) % m)
                             for a, b in product(range(m), repeat=2)}
                    assert orbit <= remaining
                    remaining -= orbit
                    neighbors = graph(d, e, r, m, u, v)
                    length = 0
                    if neighbors is not None:
                        length = 4
                        while length <= len(neighbors) and not has_cycle(neighbors, length):
                            length *= 2
                        assert length <= len(neighbors), (d, e, r, m, u, v)
                    by_length[length] += len(orbit)
                    conjugacy_histogram[length] += 1
                    witnesses.setdefault(length, (n, d, e, r, m, u, v))
        assert sum(by_length.values()) == sum(divisors(n)) * sum(m*m for m in divisors(n))
        for length, count in by_length.items():
            histogram[length] += count
        print(n, dict(sorted(by_length.items())), flush=True)
    print("all subgroups", dict(sorted(histogram.items())))
    print("conjugacy classes", dict(sorted(conjugacy_histogram.items())))
    print("first parameters per length (n,d,e,r,m,u,v)", witnesses)


if __name__ == "__main__":
    main()
