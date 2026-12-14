"""Finite pendant-height test for the odd-arm theta reduction.
The pole in the F colour class comes first on each arm.  The root of a
pendant tree is the first vertex off the core; its parent is not counted.
"""
from functools import cache
import sys

F = {2**j - 1 for j in range(1, 10)}
D = {2**j - 2 for j in range(2, 10)}


def rooted_profiles(height):
    # P[h][(f,d)] is the minimum number of vertices for this exact profile.
    P = [{((0,), (0,)): 1}]
    for _ in range(height):
        new = {}

        def record(f, d, cost):
            key = tuple(sorted(f)), tuple(sorted(d))
            new[key] = min(new.get(key, cost), cost)

        for (f, d), cost in P[-1].items():
            f, d = {i + 1 for i in f}, {i + 1 for i in d}
            if f.isdisjoint(F):
                record(f | {0}, d, cost + 1)
            if d.isdisjoint(D):
                record(f, d | {0}, cost + 1)
            for level in P:
                for (g, e), k in level.items():
                    g, e = {i + 1 for i in g}, {i + 1 for i in e}
                    if (all(i + j not in F for i in f for j in g)
                            and all(i + j not in D for i in d for j in e)):
                        record(f | g, d | e, cost + k + 1)
        P.append(new)
    return P


def mask(vals):
    return sum(1 << x for x in set(vals))


def check(height, profiles):
    # T or a child whose root belongs to F (type E). Only D is needed below.
    letters = sorted({(0,)} | {tuple(i + 1 for i in d)
                    for h in range(height + 1) for f, d in profiles[h] if 0 in f})

    @cache
    def compatible(a, b, distance):
        return all(i + j + distance not in D for i in letters[a] for j in letters[b])

    words = [()]
    arms = []
    counts = []
    while words:
        words = [w + (t,) for w in words for t in range(len(letters))
                 if all(compatible(s, t, 2 * (len(w) - i)) for i, s in enumerate(w))]
        counts.append(len(words))
        if len(counts) >= 2:
            arms.extend(words)

    spectra = []
    for w in arms:
        n = len(w)
        a = {2 * i + 1 + k for i, t in enumerate(w) for k in letters[t]}
        b = {2 * (n - i) + k for i, t in enumerate(w) for k in letters[t]}
        spectra.append((mask(a), mask(b), 2*n + 1))

    # Column k lists all arms with a D endpoint at depth k from each pole.
    columns = [{}, {}]
    lengths = {}
    for n, (a, b, length) in enumerate(spectra):
        for col, row in zip(columns, (a, b)):
            while row:
                t = row & -row
                i = t.bit_length() - 1
                col[i] = col.get(i, 0) | 1 << n
                row -= t
        lengths[length] = lengths.get(length, 0) | 1 << n

    @cache
    def exclude(row, pole):
        bad = 0
        while row:
            t = row & -row
            i = t.bit_length() - 1
            for d in D:
                bad |= columns[pole].get(d - i, 0)
            row -= t
        return bad

    neighbors = []
    for n, (a, b, length) in enumerate(spectra):
        bad = exclude(a, 0) | exclude(b, 1)
        for m, bits in lengths.items():
            total = m + length
            if not total & (total - 1):
                bad |= bits
        # Retain only neighbors with index >= n, including possible loops.
        neighbors.append(((1 << len(arms)) - (1 << n)) & ~bad)
    triples = 0
    for a in neighbors:
        b = a
        while b:
            t = b & -b
            triples += (a & neighbors[t.bit_length() - 1]).bit_count()
            b -= t
    return len(counts) - 1, len(arms), sum(a.bit_count() for a in neighbors), triples


if __name__ == "__main__":
    bounds = list(map(int, sys.argv[1:])) or [4, 6, 8, 12, 14, 20, 30]
    if any(h < 0 or h > 30 for h in bounds):
        raise SystemExit("verified parameter range: 0 through 30")
    P = rooted_profiles(32)
    assert all(len(level) == 1 for level in P)
    assert min(P[32].values()) == 71
    print("minimum order of a rooted branch of height 32:", min(P[32].values()))
    for h in bounds:
        result = check(h, P)
        print(h, *result, flush=True)
        assert result[-1] == 0
