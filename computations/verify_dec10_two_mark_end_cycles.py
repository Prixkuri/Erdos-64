"""Check the exceptional rooted profiles and the central cycle in a cactus."""
from verify_dec10_two_mark_cactus import X, depths, linear
from verify_dec10_two_mark_unicycle import sites, valid


def profile(f, d):
    return frozenset(f), frozenset(d)


def contains(p, q):
    return q[0] <= p[0] and q[1] <= p[1]


def minimal(ps):
    return {p for p in ps if not any(p != q and contains(p, q) for q in ps)}


def shift(p):
    return tuple(frozenset(i + 1 for i in v if i < 7) for v in p)


def together(p, q, k=0, fbad=(1, 3, 7), dbad=(2, 6)):
    if any(a + b + k in fbad for a in p[0] for b in q[0]):
        return False
    return not any(a + b + k in dbad for a in p[1] for b in q[1])


small = [profile(f, d) for f, d in (
    ([0], [0]), ([1], [0, 1]), ([0, 2], [1, 2]),
    ([1, 3], [1, 2, 3]), ([0, 2, 4], [2, 3, 4]))]
pure = small + [profile([0, 2, 4, 6], []), profile([1, 3, 5], [])]
raw = set()
for n in (3, 5):
    words = [w for w in linear(n, 0) if all(valid(w[i:] + w[:i]) for i in range(n))]
    projected = set()
    for w in words:
        f, d = depths(w)
        projected.add(profile({i for i in f if i <= 7}, {i for i in d if i <= 7}))
    raw.update(minimal(projected))

mixed = minimal(raw)
while True:
    nxt = set(mixed)
    for m in mixed:
        u = shift(m)
        for v in [profile([0], []), profile([], [0])] + [shift(t) for t in list(mixed) + pure]:
            if together(u, v):
                nxt.add(profile(u[0] | v[0], u[1] | v[1]))
    nxt = minimal({p for p in nxt if not any(contains(p, s) for s in small)})
    if nxt == mixed:
        break
    mixed = nxt

ordinary = [(t, profile(f, d)) for t, f, d in sites]
exceptional = [("M", p) for p in sorted([shift(m) for m in mixed] + list(raw),
                                         key=lambda v: (sorted(v[0]), sorted(v[1])))]
alphabet = ordinary + exceptional


def ok(w):
    for i, (t, p) in enumerate(w):
        for j in range(i + 1, len(w)):
            u, q = w[j]
            if not together(p, q, j-i, (1, 3, 7, 15), (2, 6, 14)):
                return False
            if not (j-i) % 2 and t in ("O", "T") and u in ("O", "T"):
                if all(s == "T" or (s != "M" and (s == "E") == bool(k % 2))
                       for k, (s, _) in enumerate(w[i:j+1])):
                    return False
    return True


if __name__ == "__main__":
    print("terminal rooted profiles:", len(raw), "after bridges:", len(mixed))
    for f, d in sorted(mixed, key=lambda v: (sorted(v[0]), sorted(v[1]))):
        print(sorted(f), sorted(d))
    words = [(x,) for x in exceptional]
    for n in range(2, 17):
        words = [s for w in words for x in alphabet
                 if ok(s := (w + (x,) if n % 2 == 0 else (x,) + w))]
        if n >= 3:
            assert not any(all(ok(w[i:] + w[:i]) for i in range(n)) for w in words)
        print("linear words", n, len(words))
    assert not words
