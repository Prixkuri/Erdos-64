"""Check all one- and two-chord cycles and the stated sixteen-cycles."""

from collections import Counter
from itertools import combinations


def is_power(n):
    return n >= 4 and n & (n-1) == 0


def verify(t):
    n = 3 << t
    blocks = n // 8
    partner = [-1] * n
    for x in range(0, n, 2):
        partner[x] = ((4 if x % 4 == 0 else 0) - x) % n
    for k in range(blocks):
        target = (blocks//2 - 1 - k) % blocks
        if (target-k) % blocks >= blocks//2:
            continue
        for r in (1, 3, 5, 7):
            x, y = 8*k+r, 8*target+(r+2) % 8
            partner[x], partner[y] = y, x
    assert all(0 <= y < n and x != y and partner[y] == x for x,y in enumerate(partner))
    chords = [(x,y) for x,y in enumerate(partner) if x < y]
    counts = Counter(min(y-x, n-y+x) for x,y in chords)
    for d in range(1, n//2+1):
        expected = 4 if d % 8 == 4 else {10:6, 2:2}.get(d % 16, 0)
        assert counts[d] == expected
    assert len(counts) == n//8 and not is_power(n)
    for x,y in chords:
        assert not is_power(y-x+1) and not is_power(n-y+x+1)
    for first, second in combinations(chords, 2):
        a,b,c,d = sorted((*first, *second))
        # Each of the two alternate arc pairings closes a single cycle
        # exactly when it differs from the pairing given by the two chords.
        if (a,b) not in (first, second):
            assert not is_power(b-a+d-c+2)
        if (b,c) not in (first, second):
            assert not is_power(c-b+n+a-d+2)
    seen = set()
    for y in range(16*((n//8+15)//16), n//4+1, 16):
        vertices = [x % n for x in (y,y-1,y-2,y-3,y-4,-y+8,-y+9,-y+10,-y+11,
                                     -y+12,y-8,y-7,y-6,-y+6,-y+5,-y+4)]
        assert len(set(vertices)) == 16 and seen.isdisjoint(vertices)
        seen.update(vertices)
        edges = list(zip(vertices, vertices[1:] + vertices[:1]))
        assert sum(partner[x] == z for x,z in edges) == 4
        assert all(partner[x] == z or (x-z) % n in (1,n-1) for x,z in edges)
    return n, len(counts), len(seen)//16


if __name__ == "__main__":
    for exponent in range(5, 11):
        print("order, distinct spans, packed sixteen-cycles:", *verify(exponent))
