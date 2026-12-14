"""Cycle with one attachment to its parent, using the nine ordinary site types."""
from verify_dec10_two_mark_unicycle import aligned, sites, valid

X = ("X", set(), set())


def linear(n, pos):
    words = [()]
    for i in range(n):
        options = (X,) if i == pos else sites
        words = [w + (s,) for w in words for s in options if valid(w + (s,))]
    return words


def depths(w):
    f, d = set(), set()
    for i, (_, a, b) in enumerate(w[1:], 1):
        for gap in {i, len(w) - i}:
            f.update(gap + j for j in a)
            d.update(gap + j for j in b)
    return f, d


if __name__ == "__main__":
    words = [w for w in linear(8, 4) if aligned(w[:4]) and aligned(w[5:])]
    assert all(aligned(w) for w in words)
    print("eight-site words aligned on both sides:", len(words))
    for n in (3, 5, 6, 7):
        words = [w for w in linear(n, 0)
                 if all(valid(w[i:] + w[:i]) for i in range(n))]
        print(f"rooted cycle {n}: {len(words)} admissible")
        if n == 7:
            assert not words
        if n == 6:
            odd = 0
            for w in words:
                f, d = depths(w)
                assert len({a % 2 for a in f}) == 1
                if min(f) % 2:
                    odd += 1
                    assert {1, 3, 5} <= f and (7 in f or {2, 3} <= d)
            print("six-site words with F at odd depths:", odd)
