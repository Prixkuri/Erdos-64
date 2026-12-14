"""Independent AAAB certificate for cubic graphs covered by pentagons.

Every nonclosing T or K turn uses C or D. For m >= 60 internal turns,
reserve two B slots for a unit increment. At a D slot this means restricting
{2,5,6} to {5,6}; at every other D use {2,5}. A C supplies increments 1
and 3 independently. At the closing turn keep its endpoints, except use C
at K and {3,6} or {4,7} at X or Y. At closing D use {2,5}. All remaining
increments are 1 and 3, so the attainable interval has no gap. Its maximum
minus twice its minimum is at least m - 3 ceil(m/4) - 10 - 2 >= 0.

The bounded calculation leaves one longest-path suffix T,P1,P2,P3 up to
reflection. All P turns are A in phases 0,1,2. T.1 joins P1.0. At P3 the
unused exits join T.3 and P1.2. Try the other A exit of P2. If this reaches
a block outside the prefix through P2, the new path is longest; the same
exception forces the new end to touch T.3, whose external edge already goes
to P3. This gives parallel edges between P2 and P3, and hence a 4- or 8-cycle.
Thus P2's alternate exit returns to the prefix. Its last two turns are AA,
and the single-return list forces AAAC/A (T can supply C but neither A nor
B). The target is a P block S two positions before T. Since T's exit is
long-arm port 1, its C entry is central. One can therefore reverse the suffix
to T,P3,P2,P1; P3 enters via 1 and exits via 0 (reflect if necessary), P2 and
P1 both enter via 1. On this longest path P2's alternate A exit must again
join S. The two edges from P2 to S use different ports (4 and 2), and these
parallel edges between pentagons give a 4- or 8-cycle.
"""

from functools import cache
from itertools import product

from verify_pentagon_cluster_turns import SPECTRA, verify_ports


# Theta ports: 0 is the short-arm midpoint. Long arms have ports 1,2
# and 3,4 in order. In the triple cluster every pair has the same spectrum.
PORTS = {"P": range(5), "T": range(5), "K": range(3)}
POWERS = sum(1 << (1 << j) for j in range(2, 10))


def turn(block, entry, exit):
    assert entry != exit
    if block == "P":
        return "A" if (entry - exit) % 5 in (1, 4) else "B"
    if block == "K":
        return "K"
    if 0 in (entry, exit):
        return "C"
    if (entry - 1) // 2 == (exit - 1) // 2:
        return "D"
    return "X" if entry % 2 == exit % 2 else "Y"


def extend(bits, label):
    result = 0
    for length in SPECTRA[label]:
        result |= bits << length
    return result


@cache
def lengths(a, b, c, d):
    counts = [a, b, c, d]
    for i, label in enumerate("ABCD"):
        if counts[i]:
            counts[i] -= 1
            return extend(lengths(*counts), label)
    return 1


def verify_single_returns():
    # k-1 internal turns. A triple cluster can use the subset C of K.
    failures = set()
    for m in range(1, 60):
        for b_slots in {m // 4, (m + 3) // 4}:
            for b in range(b_slots + 1):
                for a in range(m - b_slots + 1):
                    for c in range(m - a - b + 1):
                        d = m - a - b - c
                        reachable = lengths(a, b, c, d)
                        for closing in SPECTRA:
                            if not extend(reachable, closing) & POWERS:
                                word = "A"*a + "B"*b + "C"*c + "D"*d
                                failures.add((word, closing))
    expected = {("A", "Y"), ("D", "Y"), ("BC", "B"), ("AA", "A"),
                ("AAA", "X"), ("AAAC", "A"), ("AAAB", "A"), ("ABBCC", "B")}
    assert failures == expected, failures ^ expected
    return sorted(failures, key=lambda pair: (len(pair[0]), pair))


@cache
def has_power(word):
    reachable = 1
    for label in word:
        reachable = extend(reachable, label)
    return bool(reachable & POWERS)


def routes(phase):
    step = 2 if phase == 3 else 1
    # One representative of each directed interior route under port symmetries.
    return (("P", 0, step), ("T", 0, 1), ("T", 1, 0), ("T", 1, 2), ("K", 0, 1))


def terminal_pairs(phase):
    step = 2 if phase == 3 else 1
    # With center input choose the two ends of a single long arm.
    return (("P", 0, step, 5-step), ("T", 0, 1, 2), ("T", 1, 0, 2), ("K", 0, 1, 2))


def failed_ports(path, terminal_turn, k):
    index = len(path) + 1 - k
    block, entry, exit = path[index]
    inside = "".join(turn(*route) for route in path[index+1:]) + terminal_turn
    return [p for p in PORTS[block] if p not in (entry, exit)
            and not has_power(inside + turn(block, exit, p))]


def verify_exit_pairs():
    survivors = set()
    for longest, phase in product(range(2, 7), range(4)):
        route_options = [routes((phase + i - longest + 1) % 4)
                         for i in range(1, longest-1)]
        # The oldest block only needs an exit. Allow every other port to be free.
        for first in (("P", -1, 0), ("T", -1, 0), ("T", -1, 1), ("K", -1, 0)):
            for middle in product(*route_options):
                path = (first,) + middle
                for block, entry, left, right in terminal_pairs(phase):
                    for far, near in ((left, right), (right, left)):
                        far_ports = failed_ports(path, turn(block, entry, far), longest)
                        if not far_ports:
                            continue
                        for short in range(2, longest+1):
                            near_ports = failed_ports(path, turn(block, entry, near), short)
                            j = longest - short
                            for u, v in product(far_ports, near_ports):
                                if j == 0:
                                    if u == v:
                                        continue  # each port has one external edge
                                    third = turn(first[0], u, v)
                                else:
                                    third = turn(first[0], u, first[2])
                                    third += "".join(turn(*r) for r in path[1:j])
                                    third += turn(path[j][0], path[j][1], v)
                                if not has_power(third + turn(block, far, near)):
                                    survivors.add((phase, path, block, entry, far, near,
                                                   longest, u, short, v))
    expected_path = (("T", -1, 1), ("P", 0, 1), ("P", 0, 1))
    expected = {(2, expected_path, "P", 0, far, near, 4, 3, 3, 2)
                for far, near in ((1, 4), (4, 1))}
    assert survivors == expected, survivors ^ expected
    return sorted(survivors)


if __name__ == "__main__":
    verify_ports()
    print("single-return exceptions", verify_single_returns())
    print("double-return exceptions", verify_exit_pairs())
