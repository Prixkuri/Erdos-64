"""Test locally injective images of five simple hexagonal faces in a subcubic graph."""

from functools import lru_cache
from itertools import chain, combinations

from verify_hex_patch import close_pairs, forbidden_cycles, hex_patch


def verify():
    patch = dict(enumerate(hex_patch()))
    faces = list(forbidden_cycles(patch, (6,)))
    assert len(faces) == 5
    distinct = close_pairs(patch, 2)
    for face in faces:
        distinct.update(combinations(sorted(face), 2))

    @lru_cache(maxsize=None)
    def exclude(labels):
        quotient = {label: set() for label in labels}
        for vertex, neighbors in patch.items():
            quotient[labels[vertex]].update(labels[v] for v in neighbors)
        blocked = {tuple(sorted((labels[u], labels[v]))) for u, v in distinct}

        def possible_merges(vertices):
            return [pair for pair in combinations(sorted(vertices), 2) if pair not in blocked]

        def next_choices(obstructions):
            best = None
            for obstruction in obstructions:
                choices = possible_merges(obstruction)
                if not choices:
                    return []
                if best is None or len(choices) < len(best):
                    best = choices
            return best

        oversized_neighborhoods = (
            four for neighbors in quotient.values() for four in combinations(sorted(neighbors), 4)
        )
        merges = next_choices(chain(forbidden_cycles(quotient, (4, 8, 16)), oversized_neighborhoods))
        if merges is None:
            odds = list(forbidden_cycles(quotient, tuple(range(3, len(quotient) + 1, 2))))
            unions = (a + b for a, b in combinations(odds, 2) if set(a).isdisjoint(b))
            merges = next_choices(unions)
        if merges is None:
            raise AssertionError(f"surviving quotient: {labels}")
        for keep, remove in merges:
            exclude(tuple(keep if label == remove else label for label in labels))

    exclude(tuple(patch))
    print(f"patch vertices={len(patch)}; all {exclude.cache_info().misses} partitions excluded")


if __name__ == "__main__":
    verify()
