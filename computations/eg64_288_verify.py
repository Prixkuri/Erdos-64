"""Verify the 680-vertex plane cubic turn assignment of costs 2, 8, 8."""
from collections import Counter, defaultdict

from eg64_weighted_plane_verify import (
    icosahedron_faces, little_cells, short_cycles, weighted_girth,
)


# In each noncollapsed triangle, digit j marks its unique cheap corner.
CHEAP_CORNERS = "2111000101001200100111020011220120"


def substrate():
    triangles = []
    ids = {}
    collapse = {}
    for face in icosahedron_faces():
        def point(coords):
            key = tuple(sorted((v, c) for v, c in zip(face, coords) if c))
            return ids.setdefault(key, len(ids))

        collapse[point((3, 1, 2))] = point((2, 2, 2))
        for cell in little_cells():
            triangles.append(tuple(point(b) for b in cell))

    cells = []
    for triangle in triangles:
        mapped = tuple(collapse.get(v, v) for v in triangle)
        if len(set(mapped)) == 3:
            cells.append(mapped)
    assert len(set(tuple(sorted(t)) for t in cells)) == len(cells) == 680
    sides = defaultdict(list)
    degree = Counter()
    for u, triangle in enumerate(cells):
        degree.update(triangle)
        for j in range(3):
            side = tuple(sorted((triangle[(j+1) % 3], triangle[(j+2) % 3])))
            sides[side].append((u, j))
    adj = [[-1] * 3 for _ in cells]
    for incidences in sides.values():
        (u, i), (v, j) = incidences
        adj[u][i], adj[v][j] = v, u
    assert len(sides) == 1020 and Counter(degree.values()) == {5: 52, 6: 270, 8: 20}
    assert all(-1 not in row and len(set(row)) == 3 and u not in row for u, row in enumerate(adj))
    return adj


if __name__ == '__main__':
    graph = substrate()
    assert len(CHEAP_CORNERS) == 34
    turns = [[2 if j == int(digit) else 8 for j in range(3)] for digit in CHEAP_CORNERS] * 20
    counts, minima = short_cycles(graph, turns, 16)
    girth = weighted_girth(graph, turns)
    assert girth == 68 and min(minima.values()) == 34
    # A longer cycle has at least 17 turns and each costs at least two.
    print('680 vertices, 1020 edges, 342 faces, minimum cycle cost', girth // 2)
    print('edges, count, minimum:', [(k, counts[k], minima[k]) for k in sorted(counts)])
