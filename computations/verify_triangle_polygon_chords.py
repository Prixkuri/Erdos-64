"""Maximum number of matching chords avoiding a cycle s with a power in [2s, 3s]."""

from itertools import combinations


def good(length):
    return 1 << (2 * length - 1).bit_length() <= 3 * length


def compatible(order, first, second):
    corners = sorted(first + second)
    if len(set(corners)) < 4:
        return False
    # The two disjoint circular arcs can pair consecutive endpoints in two ways.
    for shift in (0, 1):
        a, b, c, d = corners[shift:] + corners[:shift]
        if {a, b} in (set(first), set(second)):
            continue
        if good(2 + (b - a) % order + (d - c) % order):
            return False
    return True


def creates_good_cycle(order, matching):
    """Every newly created cycle is the last chord plus a former simple path."""
    start, end = matching[-1]
    neighbors = [[(i + 1) % order, (i - 1) % order] for i in range(order)]
    for u, v in matching[:-1]:
        neighbors[u].append(v)
        neighbors[v].append(u)

    def walk(vertex, seen, vertices):
        if vertex == end:
            return good(vertices)
        for neighbor in neighbors[vertex]:
            bit = 1 << neighbor
            if not seen & bit and walk(neighbor, seen | bit, vertices + 1):
                return True
        return False

    return walk(start, 1 << start, 1)


def maximum_chords(order):
    assert not good(order)
    chords = [
        (a, b) for a, b in combinations(range(order), 2)
        if 2 <= b - a <= order - 2
        and not good(b - a + 1) and not good(order - b + a + 1)
    ]
    later = []
    for i, first in enumerate(chords):
        later.append(sum(
            1 << j for j in range(i + 1, len(chords))
            if compatible(order, first, chords[j])
        ))
    best = 0

    def extend(matching, candidates):
        nonlocal best
        if len(matching) >= 3 and creates_good_cycle(order, matching):
            return
        best = max(best, len(matching))
        while len(matching) + candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            j = bit.bit_length() - 1
            extend(matching + [chords[j]], candidates & later[j])

    # Rotation places an endpoint of the first chord at zero. No other chord
    # of the matching uses zero, so this chord comes first in lexicographic order.
    for i, chord in enumerate(chords):
        if chord[0] == 0:
            extend([chord], later[i])
    return best


if __name__ == "__main__":
    for q in (5, 9, 10, *range(17, 22), *range(33, 43)):
        maximum = maximum_chords(q)
        print(q, maximum, q - 2 * ((q + 2) // 3) - 2 * maximum)
