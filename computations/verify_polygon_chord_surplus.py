"""Upper-bound chord counts by pairwise compatibility and disjoint shortcut gains."""

import argparse
from itertools import combinations

from verify_triangle_polygon_chords import compatible, creates_good_cycle, good


def clique_upper(order, chords, anchored=False):
    neighbors = [0] * len(chords)
    for i, chord in enumerate(chords):
        for j in range(i + 1, len(chords)):
            if compatible(order, chord, chords[j]):
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
    best = 0

    def search(mask, size):
        nonlocal best
        best = max(best, size)
        if size + mask.bit_count() <= best:
            return
        # A proper coloring bounds every clique of the candidate graph. The
        # first j color classes also bound a clique in the corresponding prefix.
        uncolored = mask
        ordered = []
        colors = 0
        while uncolored:
            colors += 1
            available = uncolored
            while available:
                bit = available & -available
                j = bit.bit_length() - 1
                ordered.append((bit, colors))
                uncolored ^= bit
                available &= uncolored & ~neighbors[j]
        for bit, color in reversed(ordered):
            if size + color <= best:
                return
            mask ^= bit
            search(mask & neighbors[bit.bit_length() - 1], size + 1)

    if anchored:
        # Rotate one endpoint of a nonempty matching to 0; its unique chord
        # at 0 then precedes all others in lexicographic order.
        for i, chord in enumerate(chords):
            if chord[0] == 0:
                search(neighbors[i] & ~((1 << (i + 1)) - 1), 1)
    else:
        search((1 << len(chords)) - 1, 0)
    return best


def exact_small_group(order, chosen, candidates):
    best = len(chosen)
    for i, chord in enumerate(candidates):
        extended = chosen + [chord]
        if not creates_good_cycle(order, extended):
            later = [c for c in candidates[i + 1:] if compatible(order, chord, c)]
            best = max(best, exact_small_group(order, extended, later))
    return best


def bounds(order, exact_through=0):
    power = 1 << (order.bit_length() - 1)
    assert not good(order)
    delta = order - power
    allowed = [
        d for d in range(2, order // 2 + 1)
        if not good(d + 1) and not good(order - d + 1)
    ]
    short = [d for d in allowed if d <= delta]
    long = {d for d in allowed if d > delta}
    assert all(d >= power // 2 for d in long)
    long_chords = [
        (a, b) for a, b in combinations(range(order), 2)
        if min(b - a, order - b + a) in long
    ]
    long_bound = clique_upper(order, long_chords, anchored=True)
    if order % 2 == 0 and long == {order // 2} and good(order // 2 + 3):
        # Three diameters plus alternate arcs give a cycle of length order/2+3.
        long_bound = min(long_bound, 2)

    cost = {}
    for d in short:
        # The chosen [0,d] and any shorter intersecting arc [a,a+s] have
        # distinct endpoints, so 1-s <= a <= d-1 after choosing a lift.
        candidates = []
        for s in short:
            if s > d:
                continue
            for a in range(1 - s, d):
                chord = tuple(sorted((a % order, (a + s) % order)))
                if compatible(order, (0, d), chord):
                    candidates.append(chord)
        if d <= exact_through:
            cost[d] = exact_small_group(order, [(0, d)], candidates)
        else:
            cost[d] = 1 + clique_upper(order, candidates)
    gain_budget = delta - 1
    maximum = [0] * (gain_budget + 1)
    for gain in range(1, gain_budget + 1):
        maximum[gain] = max(
            [maximum[gain - 1]] +
            [maximum[gain - d + 1] + cap for d, cap in cost.items() if d - 1 <= gain]
        )
    return maximum[-1], long_bound


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int, nargs="?", default=65)
    parser.add_argument("end", type=int, nargs="?", default=85)
    parser.add_argument("--exact-through", type=int, default=0, metavar="SPAN",
                        help="check all cycles in shortcut groups of span at most SPAN")
    args = parser.parse_args()
    for order in range(args.start, args.end + 1):
        if good(order):
            continue
        s, l = bounds(order, args.exact_through)
        surplus = order - 2 * ((order + 2) // 3) - 2 * (s + l)
        print(order, s, l, surplus, flush=True)
