"""Verify local port spectra and every bounded return in mixed pentagon clusters."""

from itertools import combinations, combinations_with_replacement, product


SPECTRA = {
    "A": (2, 5),
    "B": (3, 4),
    "C": (3, 4, 6, 7),
    "D": (2, 5, 6),
    "X": (3, 5, 6),
    "Y": (4, 5, 7),
    "K": (3, 4, 5, 6, 7),
}


def port_spectrum(edges, source, target):
    graph = {}
    for u, v in edges:
        graph.setdefault(u, set()).add(v)
        graph.setdefault(v, set()).add(u)

    def visit(u, path):
        if u == target:
            return {len(path)}
        lengths = set()
        for v in graph[u] - path:
            lengths.update(visit(v, path | {v}))
        return lengths

    return tuple(sorted(visit(source, {source})))


def verify_ports():
    theta = [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1)]
    wheel = [(0, 1), (1, 4), (0, 2), (2, 5), (0, 3), (3, 6),
             (4, 5), (5, 6), (6, 4)]
    expected = ("C", "C", "C", "C", "D", "X", "Y", "Y", "X", "D")
    for pair, label in zip(combinations(range(2, 7), 2), expected):
        assert port_spectrum(theta, *pair) == SPECTRA[label]
    for pair in combinations((1, 2, 3), 2):
        assert port_spectrum(wheel, *pair) == SPECTRA["K"]
    failures = set()
    for u, v in combinations_with_replacement(SPECTRA, 2):
        lengths = {i + j for i in SPECTRA[u] for j in SPECTRA[v]}
        if not lengths & {4, 8, 16}:
            failures.add((u, v))
    assert failures == {("A", "Y"), ("D", "Y")}


def verify_small_returns():
    powers = sum(1 << (1 << j) for j in range(2, 9))
    failures = set()
    for phase, ordinary, large in product(range(3), range(6), range(16)):
        if not ordinary + large:
            continue
        b = sum((phase - j) % 3 == 2 for j in range(ordinary))
        a = ordinary - b
        for c in range(large + 1):
            d = large - c
            for closing in SPECTRA:
                lengths = 1
                for label in "A"*a + "B"*b + "C"*c + "D"*d + closing:
                    additions = SPECTRA[label]
                    updated = 0
                    for change in additions:
                        updated |= lengths << change
                    lengths = updated
                if not lengths & powers:
                    failures.add((a, b, c, d, closing))
    expected = {(1, 0, 0, 0, "Y"), (0, 0, 0, 1, "Y"),
                (2, 0, 0, 0, "A"), (3, 1, 0, 0, "A"),
                (0, 1, 1, 0, "B")}
    assert failures == expected, failures


def verify_long_residues():
    survivors = set()
    for total in range(4):
        for c in range(total + 1):
            d = total - c
            for e in range(3):
                for w in range(1 + int(e != 0)):
                    for label, spectrum in SPECTRA.items():
                        lower = 2*e + w + 3*c + 2*d + min(spectrum)
                        upper = 5*e - w + 7*c + 6*d + max(spectrum)
                        for x in range(upper // 2 + 1, lower):
                            if x % 7 in (1, 2, 4):
                                survivors.add((c, d, e, w, label, x))
    assert survivors == {(1, 0, 1, 1, "B", 8)}, survivors


if __name__ == "__main__":
    verify_ports()
    verify_small_returns()
    verify_long_residues()
    print("Verified port spectra, two-block cycles, bounded returns, and residues.")
