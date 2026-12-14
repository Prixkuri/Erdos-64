"""Check the short quotient cycles in the uniform odd polygon factor bounds."""

from itertools import product


CASES = [
    (7, 4, 4, (1, 1, 2, 3)),
    (9, 4, 5, (1, 2, 4)),
    (11, 4, 6, (1, 4, 2, 5)),
    (13, 5, 5, (1, 3, 6)),
    (15, 5, 6, (2, 4, 7)),
    (17, 4, 7, (3, 4, 5, 8)),
    (19, 5, 6, (1, 5, 9, 8)),
    (21, 6, 7, (1, 8, 10)),
    (23, 5, 6, (1, 3, 10, 11)),
    (25, 6, 6, (1, 2, 9, 12)),
    (27, 6, 7, (1, 3, 10, 13)),
    (29, 7, 8, (3, 14, 6)),
    (31, 7, 8, (2, 15, 5)),
]


def distances(q, delta):
    return min(delta % q, -delta % q)


def extend(q, lengths, turn):
    if turn == 0:
        return lengths << 1
    return lengths << (turn + 1) | lengths << (q + 1 - turn)


def verify(q, girth, word, shared_port):
    period = len(word)
    radius = q // 2
    assert radius in word
    assert period * (q + 2) > 3 * sum(d + 1 for d in word)
    cutoff = period * (q - 3) + 1
    powers = 0
    power = 4
    while power <= q * (cutoff + period):
        powers |= 1 << power
        power *= 2

    largest_miss = None
    for phase in range(period):
        def turn(j):
            return word[(j + phase) % period]

        shorter_returns = []
        internal = 1
        shortest_internal = 0
        for k in range(2, cutoff + period):
            d = turn(2 - k)
            internal = extend(q, internal, d)
            shortest_internal += 1 + d
            if k >= cutoff:
                # These period-many inequalities propagate to every larger k.
                assert (q + 2) * k >= 3 * (shortest_internal + radius + 1)
                continue
            if k < girth:
                continue
            ends = [e for e in range(0 if shared_port else 1, radius + 1)
                    if extend(q, internal, e) & powers == 0]
            if not ends:
                continue
            largest_miss = max(largest_miss or 0, k)
            for h, near_closures in shorter_returns:
                if k - h + 2 < girth:
                    continue
                third = extend(q, 1, distances(q, 2 * turn(0)))
                for j in range(2 - k, 1 - h):
                    third = extend(q, third, turn(j))
                for far, near, sign in product(ends, near_closures, (-1, 1)):
                    changed = distances(q, turn(1 - h) + sign * near)
                    if changed or shared_port:
                        assert extend(q, extend(q, third, far), changed) & powers
            shorter_returns.append((k, ends))
    return cutoff, largest_miss


if __name__ == "__main__":
    for polygon, cubic_girth, general_girth, pattern in CASES:
        for girth, shared in ((cubic_girth, False), (general_girth, True)):
            cutoff, last = verify(polygon, girth, pattern, shared)
            print(f"C{polygon}: shared ports {shared}, girth {girth}, "
                  f"cutoff {cutoff}, largest failing single return {last}")
