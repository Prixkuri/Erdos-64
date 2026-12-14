"""Verify the fixed tables in ../docs/notes/eg64-dec10-two-mark-all-cacti.en.md, using only Python."""
from functools import lru_cache
from verify_dec10_two_mark_cactus import depths, linear
from verify_dec10_two_mark_unicycle import sites, valid


def record(f, d):
    return frozenset(f), frozenset(d)


def shift(p, k):
    return record((i + k for i in p[0]), (i + k for i in p[1]))


def union(p, q):
    return p[0] | q[0], p[1] | q[1]


def contained(p, q):
    return p[0] <= q[0] and p[1] <= q[1]


@lru_cache(maxsize=None)
def incompatible(p, q, gap):
    return (any(i + gap + j in (1, 3, 7, 15, 31, 63) for i in p[0] for j in q[0])
            or any(i + gap + j in (2, 6, 14, 30, 62) for i in p[1] for j in q[1]))


small = {record(f, d) for f, d in [
    ([0], [0]), ([1], [0, 1]), ([0, 2], [1, 2]),
    ([1, 3], [1, 2, 3]), ([0, 2, 4], [2, 3, 4])]}
regular = small | {record([0, 2, 4, 6], []), record([1, 3, 5], [])}
R = {record(f, d) for f, d in [
    ([1, 2], [1, 2]), ([2, 3, 4], [2, 3, 4]), ([2, 3, 5], [1, 2, 3, 4, 5]),
    ([3, 4, 5], [1, 2, 3, 4, 5]), ([1, 2, 4, 5, 6], [3, 4, 5, 6]),
    (range(3, 9), [1, 2]), (range(5, 12), [1, 2, 3, 4, 5])]}
B = (R - {record([2, 3, 5], [1, 2, 3, 4, 5])}) | {record(f, d) for f, d in [
    ([2, 3], [1, 2, 3]), ([3, 4, 5], [0, 3, 4, 5]),
    ([0, 4, 5, 6], [1, 4, 5, 6]), ([0, 4, 5, 6], [2, 3, 4, 5, 6])]}
all_m = R | {shift(b, 1) for b in B}
least_m = {p for p in all_m if not any(q != p and contained(q, p) for q in all_m)}
alphabet = [(t, record(f, d)) for t, f, d in sites] + [
    ("M", p) for p in sorted(least_m, key=lambda u: (sorted(u[0]), sorted(u[1])))]
root = ("X", record([], []))


def covers(q, choices):
    return any(contained(p, q) for p in choices)


def validate_transitions():
    assert len(R) == 7 and len(B) == 10 and len(least_m) == 14
    assert all(covers(r, B) for r in R)
    for n in (3, 5):
        for w in linear(n, 0):
            if all(valid(w[i:] + w[:i]) for i in range(n)):
                assert covers(record(*depths(w)), R)
    unary = {record([0], []), record([], [0])}
    other = {shift(p, 1) for p in regular | B}
    for b in B:
        u = shift(b, 1)
        for v in unary | other:
            if not incompatible(u, v, 0):
                assert covers(union(u, v), B | small)
    for f, _ in least_m:
        assert any(i % 2 == 0 and i <= 7 for i in f)
        assert any(i % 2 == 1 and i <= 7 for i in f)


def forbidden_cut(arc):
    if len(arc) < 3 or len(arc) % 2 == 0 or arc[0][0] not in "OT" or arc[-1][0] not in "OT":
        return False
    return all(t == "T" or (t != "M" and (t == "E") == bool(i % 2))
               for i, (t, _) in enumerate(arc))


def add_ok(old, x):
    w = old + (x,)
    return (not any(incompatible(y[1], x[1], i) for i, y in enumerate(reversed(old), 1))
            and not any(forbidden_cut(w[i:]) for i in range(len(w))))


def cyclic_ok(w):
    n = len(w)
    doubled = w + w
    return (not any(incompatible(w[i][1], w[j][1], n - j + i)
                    for i in range(n) for j in range(i + 1, n))
            and not any(forbidden_cut(doubled[i:i+k])
                        for i in range(n) for k in range(3, n + 1, 2)))


def validate_middle():
    words = [(x,) for x in alphabet if x[0] == "M"]
    for n in range(2, 17):
        front = n % 2 == 0
        words = [(w + (x,) if front else (x,) + w) for w in words for x in alphabet
                 if add_ok(w if front else w[::-1], x)]
        if n >= 3:
            assert not any(cyclic_ok(w) for w in words)
        print("line", n, len(words))
    assert not words
    words = [(x,) for x in alphabet if x[0] == "M"]
    ordinary = [x for x in alphabet if x[0] != "M"]
    for n in range(1, 9):
        words = [w + (x,) for w in words for x in ordinary if add_ok(w, x)]
        print("ordinary sites after M", n, len(words))
    assert not words


def check_rooted(n, d):
    # Positions 0 and d are M and X. Extend alternately in both directions.
    order = [0] + [(i + 1)//2 if i % 2 else n - i//2 for i in range(1, n)]

    def visit(done, records, q):
        if covers(q, R | small):
            return
        i = len(done)
        if i == n:
            ring = tuple(records[j] for j in range(n))
            assert not cyclic_ok(ring), (n, d, ring, q)
            return
        a = order[i]
        choices = ([root] if a == d else
                   [x for x in alphabet if x[0] == "M"] if a == 0 else alphabet)
        # Keep filled positions in their left-to-right order on the growing arc.
        right = i % 2 == 1
        for x in choices:
            if any(incompatible(x[1], records[j][1], length)
                   for j in done for length in (abs(j-a), n-abs(j-a))):
                continue
            old = tuple(records[j] for j in (done if right else reversed(done)))
            if not add_ok(old, x):
                continue
            records[a] = x
            gap = abs(a-d)
            plus = union(shift(x[1], gap), shift(x[1], n-gap))
            visit(done + [a] if right else [a] + done, records, union(q, plus))

    visit([], {}, record([], []))


if __name__ == "__main__":
    validate_transitions()
    validate_middle()
    for n in range(3, 24):
        if n & (n-1):
            for d in range(1, min(8, n//2) + 1):
                check_rooted(n, d)
    print("PASS: 7 rooted cycle records, 10 bridge records, 14 exceptional site records.")
