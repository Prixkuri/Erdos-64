"""Bounded order search on a connected component of largest 2-group orbits."""
from itertools import combinations
import sys


def allowed(adj, f, d):
    for s in range(len(adj)):
        def walk(x, used, length):
            # Only test simple paths. A return edge closes a simple cycle.
            if length and x > s:
                if f >> s & f >> x & 1 and not ((length + 1) & length):
                    return False
                if d >> s & d >> x & 1 and not ((length + 2) & (length + 1)):
                    return False
            if length >= 3 and (adj[x] >> s & 1) and not ((length + 1) & length):
                return False
            todo = adj[x] & ~used
            while todo:
                bit = todo & -todo
                todo -= bit
                if not walk(bit.bit_length() - 1, used | bit, length + 1):
                    return False
            return True
        if not walk(s, 1 << s, 0):
            return False
    return True


def check(limit):
    nodes = 0
    def search(adj, f, d):
        nonlocal nodes
        nodes += 1
        n = len(adj)
        for x in range(n):
            deficit = 3 - adj[x].bit_count() - ((f >> x) & 1) - ((d >> x) & 1)
            if deficit > 0:
                break
        else:
            return adj, f, d
        options = [y for y in range(n) if y != x and not (adj[x] >> y & 1)]
        if not (f >> x & 1):
            options.append(-1)
        if not (d >> x & 1):
            options.append(-2)
        for fresh in range(min(deficit, limit - n) + 1):
            for chosen in combinations(options, deficit - fresh):
                b = adj[:] + [0] * fresh
                nf, nd = f, d
                for y in (*chosen, *range(n, n + fresh)):
                    if y == -1:
                        nf |= 1 << x
                    elif y == -2:
                        nd |= 1 << x
                    else:
                        b[x] |= 1 << y
                        b[y] |= 1 << x
                if allowed(b, nf, nd):
                    witness = search(b, nf, nd)
                    if witness is not None:
                        return witness
        return None
    res = search([0], 0, 0)
    print(limit, nodes, 'CLOSED' if res is None else res, flush=True)


if __name__ == '__main__':
    # A triangle and a power-free path-length of two between F marks are legal.
    assert allowed([6, 5, 3], 0, 0) and allowed([2, 5, 2], 5, 0)
    assert not allowed([2, 5, 2], 0, 5) and not allowed([2, 5, 10, 4], 9, 0)
    assert not allowed([10, 5, 10, 5], 0, 0)
    for n in map(int, sys.argv[1:]):
        check(n)
