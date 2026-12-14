"""Verify turn-weight assignments on a plane cubic graph, using Python's stdlib."""
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import permutations


# Local corner costs in the i, j, upright-before-inverted order in little_cells.
# 0 through 5 index the lexicographic permutations of the specified costs.
FIRST_WORD = "524125313120255522500111221521543541"
SECOND_WORD = "455454555201133444021330002130221123"
CASES = [
    ((3, 6, 8), FIRST_WORD),
    ((4, 6, 7), FIRST_WORD),
    ((2, 8, 9), FIRST_WORD),
    ((4, 5, 8), SECOND_WORD),
]


def icosahedron_faces():
    faces = []
    for i in range(5):
        a, b = 1 + i, 1 + (i + 1) % 5
        c, d = 6 + i, 6 + (i + 1) % 5
        faces.extend(((0, a, b), (b, a, c), (b, c, d), (11, d, c)))
    return faces


def little_cells():
    def point(i, j):
        return (6 - i - j, i, j)

    cells = []
    for i in range(6):
        for j in range(6 - i):
            cells.append((point(i, j), point(i + 1, j), point(i, j + 1)))
            if i + j + 2 <= 6:
                cells.append((point(i + 1, j), point(i + 1, j + 1), point(i, j + 1)))
    return cells


def build_dual():
    """Glue equal barycentric points on icosahedron edges and pair the triangle sides."""
    cells = little_cells()
    assert len(cells) == 36
    points = {}
    sides = defaultdict(list)
    face_lengths = Counter()
    for face_index, face in enumerate(icosahedron_faces()):
        for cell_index, cell in enumerate(cells):
            dual_vertex = face_index * len(cells) + cell_index
            triangle = []
            for bary in cell:
                key = tuple(sorted((v, c) for v, c in zip(face, bary) if c))
                triangle.append(points.setdefault(key, len(points)))
            face_lengths.update(triangle)
            for j in range(3):
                side = tuple(sorted((triangle[(j+1) % 3], triangle[(j+2) % 3])))
                sides[side].append((dual_vertex, j))

    adj = [[-1] * 3 for _ in range(720)]
    for incident in sides.values():
        (u, j), (v, k) = incident
        adj[u][j], adj[v][k] = v, u
    assert (len(adj), len(sides), len(points)) == (720, 1080, 362)
    assert Counter(face_lengths.values()) == {5: 12, 6: 350}
    assert all(len(set(a)) == 3 and u not in a and -1 not in a for u, a in enumerate(adj))
    return adj


def short_cycles(adj, corners, max_edges):
    """Take the least vertex first, and only the orientation with second < last."""
    counts = Counter()
    minima = {}

    def walk(path):
        u = path[-1]
        for v in adj[u]:
            if v == path[0] and len(path) >= 3 and path[1] < u:
                cost = 0
                for i, x in enumerate(path):
                    entering = adj[x].index(path[i-1])
                    leaving = adj[x].index(path[(i+1) % len(path)])
                    cost += corners[x][3 - entering - leaving]
                counts[len(path)] += 1
                minima[len(path)] = min(cost, minima.get(len(path), cost))
            elif len(path) < max_edges and v > path[0] and v not in path:
                walk(path + [v])

    for u in range(len(adj)):
        walk([u])
    return counts, minima


def weighted_girth(adj, corners):
    """Independently transform turn costs to edge costs, then delete each edge."""
    # The turn omitting port j costs corners[u][j]. These assignments have
    # positive half-edge weights. All arithmetic uses twice the weight.
    doubled_ends = [[sum(vertex) - 2*w for w in vertex] for vertex in corners]
    assert min(min(row) for row in doubled_ends) > 0
    weights = []
    for u, neighbours in enumerate(adj):
        weights.append({v: doubled_ends[u][j] + doubled_ends[v][adj[v].index(u)]
                        for j, v in enumerate(neighbours)})
    best = float('inf')
    for u, neighbours in enumerate(adj):
        for v in neighbours:
            if u >= v:
                continue
            heap = [(0, u)]
            distance = {u: 0}
            while heap:
                dist, x = heappop(heap)
                if dist != distance[x]:
                    continue
                if x == v:
                    best = min(best, dist + weights[u][v])
                    break
                for y, weight in weights[x].items():
                    if (x == u and y == v) or (x == v and y == u):
                        continue
                    candidate = dist + weight
                    if candidate < distance.get(y, float('inf')):
                        distance[y] = candidate
                        heappush(heap, (candidate, y))
    return best


if __name__ == '__main__':
    graph = build_dual()
    print('720 vertices, 1080 edges, 362 faces')
    for weights, word in CASES:
        assert len(word) == 36
        orderings = list(permutations(weights))
        turns = [orderings[int(digit)] for digit in word] * 20
        # A cycle of cost <=32 has at most this many edges.
        limit = 32 // min(weights)
        counts, minima = short_cycles(graph, turns, limit)
        girth = weighted_girth(graph, turns)
        assert min(minima.values()) >= 33 and girth == 66
        print(f'{weights}: minimum cycle cost {girth // 2}')
        print('  edges, count, minimum:', [(k, counts[k], minima[k]) for k in sorted(counts)])
