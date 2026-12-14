"""Check local routes for the logarithmic bound with parallel matching edges."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from verify_small_theta_chains import glue, has_power, path_spectrum, surviving_chains


def lengths(code):
    return frozenset(map(int, code))


def sums(left, right):
    return frozenset(x + y for x, y in product(left, right))


BASE = tuple(map(lengths, ("3456", "256", "3467", "267", "356",
                           "45", "345", "456", "457")))
CORE = {frozenset({0})}
for _ in range(2):
    CORE |= {sums(s, t) for s, t in product(CORE, BASE[:4])}

# Each of these full spectra can make a failing parallel pair after contraction.
DENY = {frozenset(range(lo, hi + 1)) for lo, hi in
        ((7, 12), (7, 13), (10, 18), (10, 19))}


@cache
def roles(spectrum):
    """Four tests: arbitrary closure, fork closure, ordinary step, fixed step."""
    representations = [(tail, core != {0}) for core in CORE
                       for tail, s in enumerate(BASE) if sums(core, s) <= spectrum]
    return (bool(representations),
            spectrum not in DENY and any(t in (0, 1, 2, 3, 4, 6)
                                         for t, _ in representations),
            spectrum not in DENY and any(t <= 4 for t, _ in representations),
            spectrum not in DENY and any(t < 4 or (t == 4 and nonempty)
                                         for t, nonempty in representations))


def check_permutations(ports, spectra):
    order = len(ports)
    flags = {(i, j): roles(spectra[ports[min(i, j)], ports[max(i, j)]])
             for i in range(order) for j in range(order) if i != j}
    assert all(f[0] for f in flags.values())
    routes = [p for p in permutations(range(order))
              if all(i != j and flags[i, j][2] for i, j in enumerate(p))]
    assert any(all(flags[i, j][3] for i, j in enumerate(p)) for p in routes)
    for first, second in combinations(routes, 2):
        forks = [(a, b) for a, b in zip(first, second) if a != b]
        if len(forks) >= 2 and all(flags[a, b][1] for a, b in forks):
            return
    raise AssertionError("no branching permutations")


def verify():
    kinds = set()
    counts = Counter()
    for k in (1, 2, 3):
        for chain in surviving_chains(k):
            if any(part.startswith("125+") for part, _, _ in chain):
                continue
            for twists in product((0, 1), repeat=k - 1):
                graph, ports = glue(chain, twists)
                assert 3 <= len(ports) <= 7 and len(graph) <= 21
                spectra = {pair: frozenset(n + 1 for n in path_spectrum(graph, *pair))
                           for pair in combinations(ports, 2)}
                for (u, v), s in spectra.items():
                    # An additional edge internal to this chain between nonconsecutive
                    # original parts would immediately close one of these paths.
                    if abs(u[0] - v[0]) >= 2:
                        assert has_power(s)
                    kinds.add((s, u[0] == v[0]))
                check_permutations(ports, spectra)
                counts[k] += 1

    bad = set()
    for (s, same), (t, other_same) in product(kinds, repeat=2):
        if not (same and other_same) and not has_power(sums(s, t)):
            bad.update((s, t))
    assert bad == DENY
    assert counts == {1: 5, 2: 124, 3: 168}
    print("Checked 297 chain gluings, four exceptional spectra and all routing tables.")


if __name__ == "__main__":
    verify()
