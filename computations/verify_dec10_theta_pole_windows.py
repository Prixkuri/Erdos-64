"""Three ordinary core sites along each arm of a theta pole.

Each site is one of the nine proved lower bounds for actual marked depths.
An ordinary word is read from the pole outwards, starting at distance one.
"""
from itertools import combinations_with_replacement
from verify_dec10_two_mark_unicycle import aligned, sites, valid


def depths(word, field):
    return {i + a for i, site in enumerate(word, 1) for a in site[field]}


def compatible(p, q):
    for field, forbidden in enumerate(({1, 3, 7, 15}, {2, 6, 14, 30})):
        if any(a + b in forbidden for a in p[field] for b in q[field]):
            return False
    return True


def check():
    words = [()]
    for n in range(1, 8):
        words = [w + (s,) for w in words for s in sites if valid(w + (s,))]
        if n == 3:
            profiles = [(depths(w, 1), depths(w, 2)) for w in words]
            tally = [0, 0, 0]
            for p, q, r in combinations_with_replacement(profiles, 3):
                if all(compatible(s, t) for s, t in ((p, q), (p, r), (q, r))):
                    parities = {x % 2 for x in p[0] | q[0] | r[0]}
                    assert parities
                    tally[min(parities) if len(parities) == 1 else 2] += 1
            assert tally == [2268, 1162, 0]
            print("unordered triples by F depth parity (even, odd, mixed)", tally)
        if n >= 3:
            exceptions = [tuple(sites.index(s) for s in w) for w in words
                          if aligned(w[:3]) and aligned(w[-3:]) and not aligned(w)]
            assert exceptions == ([(0, 5, 2, 2, 5, 0)] if n == 6 else [])
            print("length", n, "exceptional words", exceptions)


if __name__ == "__main__":
    check()
