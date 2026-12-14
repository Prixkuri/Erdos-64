"""Find and check dyadic-cycle-forcing subgraphs in all abelian Haar quotients."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations

from abelian_quotients import echelon, normal


LABELS = ((0, 0), (1, 0), (0, 1))
ROOT = (0, 0, 0)
GRID = ('0120201010101202', '1202121010202021', '2010120202102020')


def find_motif(basis):
    @cache
    def neighbors(vertex):
        x, y, side = vertex
        sign = 1 - 2 * side
        return [(*normal((x + sign * a, y + sign * b), basis), 1 - side)
                for a, b in LABELS]

    if len(set(neighbors(ROOT))) != 3:
        return 'coincident', ()
    if len(basis) == 2 and basis[0][0] * basis[1][1] == 4:
        return 'cube', {(i, j, s) for i in range(basis[0][0])
                        for j in range(basis[1][1]) for s in range(2)}

    for base, other, vertical in permutations(LABELS):
        ux, uy = other[0] - base[0], other[1] - base[1]
        if normal((2 * ux, 2 * uy), basis) != (0, 0):
            continue
        vx, vy = vertical[0] - base[0], vertical[1] - base[1]
        cols = [[(*normal((i * vx + j * ux + side * base[0],
                           i * vy + j * uy + side * base[1]), basis), side)
                 for side in range(2) for j in range(2)] for i in range(3)]
        vertices = set().union(*cols)
        if len(vertices) == 12:
            assert all(y in neighbors(x) for col in cols for x in col[:2] for y in col[2:])
            assert all(cols[i+1][2+j] in neighbors(cols[i][j]) for i in (0, 1) for j in (0, 1))
            return 'threesquares', vertices

    for base, middle, far in permutations(LABELS):
        dx, dy = middle[0] - base[0], middle[1] - base[1]
        if normal((base[0] + 3 * dx - far[0], base[1] + 3 * dy - far[1]), basis) != (0, 0):
            continue
        left = [(*normal((i * dx, i * dy), basis), 0) for i in range(8)]
        right = {j: (*normal((base[0] + j * dx, base[1] + j * dy), basis), 1)
                 for j in range(1, 9)}
        vertices = set(left) | set(right.values())
        if len(vertices) == 16:
            assert all(right[j] in neighbors(left[i]) for i in range(8)
                       for j in (i, i + 1, i + 3) if j in right)
            return 'eightcolumns', vertices

    return generic_motifs(basis, neighbors, GRID)


def generic_motifs(basis, neighbors, grid):
    def theta(paths):
        size = len(paths[0]) - 1
        assert size in (2, 4, 8, 16)
        assert all(path[0] == ROOT and path[-1] == paths[0][-1]
                   and len(path) == size + 1 for path in paths)
        assert all(v in neighbors(u) for path in paths for u, v in zip(path, path[1:]))
        vertices = set().union(*paths)
        assert len(vertices) == 3 * size - 1
        return f'theta{size}', vertices

    def ladder(rungs):
        if len(rungs) == 5:
            vertices = set().union(*rungs)
            assert len(vertices) == 10
            assert all(v in neighbors(u) for u, v in rungs)
            assert all(a in neighbors(u) and b in neighbors(v)
                       for (u, v), (a, b) in zip(rungs, rungs[1:]))
            return 'ladder', vertices
        used = set().union(*rungs)
        u, v = rungs[-1]
        for a in neighbors(u):
            for b in neighbors(v):
                if a in used or b in used or b not in neighbors(a):
                    continue
                found = ladder(rungs + [(a, b)])
                if found:
                    return found

    for v in neighbors(ROOT):
        found = ladder([(ROOT, v)])
        if found:
            return found

    around = {u for v in neighbors(ROOT) for u in neighbors(v)} - {ROOT}
    for others in combinations(sorted(around), 3):
        branch = (ROOT, *others)
        links = [sorted(set(neighbors(u)).intersection(neighbors(v)))
                 for u, v in combinations(branch, 2)]
        if all(len(xs) == 1 for xs in links):
            vertices = set(branch) | {xs[0] for xs in links}
            if len(vertices) == 10:
                return 'k4twostep', vertices

    for perm in permutations(range(3)):
        paths = []
        for word in grid:
            path = [ROOT]
            for digit in word:
                path.append(neighbors(path[-1])[perm[int(digit)]])
            paths.append(path)
        if len(set().union(*paths)) == 3 * len(grid[0]) - 1 and len({p[-1] for p in paths}) == 1:
            return theta(paths)

    for size in (2, 4, 8, 16):
        if len(basis) == 2 and 2 * basis[0][0] * basis[1][1] < 3 * size - 1:
            continue
        by_end = defaultdict(lambda: [[], [], []])
        ids = {}

        def bit(v):
            return 1 << ids.setdefault(v, len(ids))

        def visit(path, seen, first):
            end = path[-1]
            if len(path) == size + 1:
                inside = seen ^ bit(ROOT) ^ bit(end)
                bins = by_end[end]
                for a, pa in bins[(first + 1) % 3]:
                    if a & inside:
                        continue
                    for b, pb in bins[(first + 2) % 3]:
                        if not (inside | a) & b:
                            return theta([pa, pb, path])
                bins[first].append((inside, path))
                return
            for v in neighbors(end):
                mask = bit(v)
                if mask & seen:
                    continue
                found = visit((*path, v), seen | mask, first)
                if found:
                    return found

        for i, v in enumerate(neighbors(ROOT)):
            found = visit((ROOT, v), bit(ROOT) | bit(v), i)
            if found:
                return found
    @cache
    def twosteps(u):
        return [(m, v) for m in neighbors(u) for v in neighbors(m) if v != u]

    def double_ladder(u, v, used, columns):
        if columns == 5:
            assert len(used) == 23
            return 'ladder4x2', used
        for m, a in twosteps(u):
            for n, b in twosteps(v):
                for k in set(neighbors(a)).intersection(neighbors(b)):
                    new = {m, a, n, b, k}
                    if len(new) != 5 or not used.isdisjoint(new):
                        continue
                    found = double_ladder(a, b, used | new, columns + 1)
                    if found:
                        return found

    for m, v in twosteps(ROOT):
        found = double_ladder(ROOT, v, {ROOT, m, v}, 1)
        if found:
            return found
    return 'unresolved', ()


def main(finder=find_motif, reduce_basis=echelon):
    pending = [()]
    seen = set()
    counts = Counter()
    failures = []
    branches = 0
    while pending:
        basis = pending.pop()
        if basis in seen:
            continue
        seen.add(basis)
        kind, vertices = finder(basis)
        counts[kind] += 1
        if kind == 'unresolved':
            failures.append(basis)
            print('unresolved', basis, flush=True)
        cuts = set()
        for (x, y, side), (u, v, other) in combinations(sorted(vertices), 2):
            if side == other:
                child = reduce_basis((*basis, (x - u, y - v)))
                assert child != basis
                cuts.add(child)
        branches += len(cuts)
        pending.extend(sorted(cuts - seen))
    print('states', len(seen), 'children', branches, dict(sorted(counts.items())))
    assert not failures, failures


if __name__ == '__main__':
    main()
