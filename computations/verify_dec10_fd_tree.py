"""Directly check the sharpness examples for the marked-tree distance theorem."""
from collections import deque
import sys

def expand(tree, f, d):
    h = [[] for _ in tree]
    nf, nd = set(), set(f)
    def attach(a, b=None):
        w = len(h)
        h.append([a])
        h[a].append(w)
        if b is not None:
            h[w].append(b)
            h[b].append(w)
        nf.add(w)
        return w
    for a, row in enumerate(tree):
        for b in row:
            if a < b:
                attach(a, b)
    for a in d:
        nd.add(attach(a))
    return h, nf, nd

def check(tree, f, d, exponent):
    n = len(tree)
    assert all(({1: i in f & d, 2: i in f | d}.get(len(row), len(row) >= 3)) for i, row in enumerate(tree))
    assert sum(map(len, tree)) == 2 * (n - 1)
    found = set()
    for a in f | d:
        dist = {a: 0}
        q = deque([a])
        while q:
            v = q.popleft()
            for w in tree[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    q.append(w)
        assert len(dist) == n
        if a in f:
            assert all(dist[b] % 2 == 0 for b in f)
        if a in d:
            for b in d - {a}:
                m = dist[b] + 2
                if m >= 4 and (m & (m - 1)) == 0:
                    found.add(m.bit_length() - 1)
    assert found == {exponent}, found

if __name__ == "__main__":
    tree, f, d = [[1], [0, 2], [1]], {0, 2}, {0, 1, 2}
    for j in range(2, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
        check(tree, f, d, j)
        print(j, len(tree), 2**j - 2)
        tree, f, d = expand(tree, f, d)
