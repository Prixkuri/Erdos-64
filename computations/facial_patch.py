"""Test all vertex identifications of specified faces in a cubic polyhedral map."""

from functools import lru_cache
from itertools import chain, combinations, product

from verify_hex_patch import close_pairs, forbidden_cycles


def corona(sizes):
    """Boundary walks around a central face with the given neighboring sizes."""
    k = len(sizes)
    faces = [tuple(range(k))]
    boundary = list(range(k, 2 * k))
    for i, size in enumerate(sizes):
        if size == 3:
            a, b = boundary[i], boundary[(i + 1) % k]
            boundary = [a if v == b else v for v in boundary]
    next_vertex = 2 * k
    for left, size in enumerate(sizes):
        right = (left + 1) % k
        if size == 3:
            faces.append((left, right, boundary[left]))
            continue
        outer = tuple(range(next_vertex, next_vertex + size - 4))
        next_vertex += len(outer)
        faces.append((left, right, boundary[right], *outer, boundary[left]))
    return faces


def verify(faces, lengths=(4, 8, 16)):
    n = max(max(f) for f in faces) + 1
    graph = [set() for _ in range(n)]
    for face in faces:
        for i, u in enumerate(face):
            v = face[i - 1]
            graph[u].add(v)
            graph[v].add(u)
    incompatible = close_pairs(graph, 2)
    for face in faces:
        incompatible.update(combinations(sorted(face), 2))
    for f, g in combinations(map(set, faces), 2):
        if len(f & g) == 2:
            incompatible.update(combinations(sorted(f | g), 2))

    @lru_cache(maxsize=None)
    def excluded(labels):
        images = [tuple(labels[u] for u in f) for f in faces]
        for f, g in combinations(images, 2):
            common = set(f) & set(g)
            if len(common) > 2:
                return True
            if len(common) == 2:
                x, y = common
                if any(abs(h.index(x) - h.index(y)) not in (1, len(h) - 1)
                       for h in (f, g)):
                    return True

        quotient = {v: set() for v in labels}
        for u, neighbors in enumerate(graph):
            quotient[labels[u]].update(labels[v] for v in neighbors)
        blocked = {tuple(sorted((labels[u], labels[v]))) for u, v in incompatible}
        best = None
        large_neighborhoods = (s for s in quotient.values() if len(s) > 3)
        for obstruction in chain(large_neighborhoods, forbidden_cycles(quotient, lengths)):
            choices = [p for p in combinations(sorted(obstruction), 2) if p not in blocked]
            if not choices:
                return True
            if best is None or len(choices) < len(best):
                best = choices
        if best is None:
            return False
        for a, b in best:
            if not excluded(tuple(a if v == b else v for v in labels)):
                return False
        return True

    result = excluded(tuple(range(n)))
    return result, excluded.cache_info().misses


def profiles(k, alphabet, lengths):
    """Possible cyclic neighbor sizes after the two- and three-face tests."""
    allowed = [j for j in alphabet if k + j - 2 not in lengths]
    pairs = {(a, b) for a, b in product(allowed, repeat=2)
             if a + b - 2 not in lengths and k + a + b - 6 not in lengths}

    def extend(row):
        if len(row) == k:
            if (row[-1], row[0]) in pairs and all(
                row <= t[i:] + t[:i] for t in (row, row[::-1]) for i in range(k)
            ):
                yield row
            return
        for j in allowed:
            if not row or (row[-1], j) in pairs:
                yield from extend(row + (j,))

    yield from extend(())


if __name__ == "__main__":
    for alphabet, lengths in [
        ((3, 5, 6), (4, 8, 16)),
        ((3, 5, 6, 7, 9), (4, 8, 16, 32)),
    ]:
        for k in alphabet:
            survivors = []
            total = states = 0
            for row in profiles(k, alphabet, lengths):
                impossible, count = verify(corona(row), lengths)
                total += 1
                states += count
                if not impossible:
                    survivors.append(row)
            print(f"max={max(alphabet)} center={k} profiles={total} partitions={states} "
                  f"remaining={survivors}", flush=True)
            if max(alphabet) == 6:
                assert all(6 in row for row in survivors)
                assert k != 6 or not survivors
            elif k == 9:
                assert survivors == [(6,) * 9]
            elif k == 6:
                assert all(all(v == 6 for v in row[::2])
                           and all(v in (7, 9) for v in row[1::2])
                           and 9 in row for row in survivors)
            else:
                assert all(6 in row or 9 in row for row in survivors)

    crown = corona((6,) * 9)
    first_new = 1 + max(max(face) for face in crown)
    for size in (7, 9):
        extra = (crown[-1][3], 9, crown[1][-2], *range(first_new, first_new + size - 3))
        impossible, states = verify(crown + [extra], (4, 8, 16, 32))
        print(f"Nine-sided center with additional {size}-face: excluded={impossible} "
              f"partitions={states}", flush=True)
        assert impossible
