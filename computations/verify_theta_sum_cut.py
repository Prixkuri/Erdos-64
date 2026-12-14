"""Check short-cycle-free completions of two three-step path graphs."""

from collections import Counter
from itertools import combinations_with_replacement, product
import sys


def factor(arms):
    # Vertex 0 and the odd interior vertices have the first colour.
    return [(0, 2+2*i, 3+2*i, 1) for i in range(arms)]


def glue(left, right, left_position, right_position, shared_vertices=2):
    paths = factor(left)
    shared = paths[0][left_position:left_position+shared_vertices]
    others = factor(right)
    other_shared = others[0][right_position:right_position+shared_vertices]
    first_colour = {0, *(p[2] for p in others)}
    if (shared[0] in {0, *(p[2] for p in paths)}) != (other_shared[0] in first_colour):
        other_shared = other_shared[::-1]
    mapping = dict(zip(other_shared, shared))
    fresh = 2+2*left
    for vertex in range(2+2*right):
        if vertex not in mapping:
            mapping[vertex] = fresh
            fresh += 1
    paths.extend(tuple(mapping[v] for v in p) for p in others)
    colours = {p[0] for p in paths} | {p[2] for p in paths}
    graph = [set() for _ in range(fresh)]
    for p in paths:
        for u, v in zip(p, p[1:]):
            graph[u].add(v)
            graph[v].add(u)
    if shared_vertices == 1:
        return graph, [None] * fresh  # Every pair of non-neighbours may be tried.
    return graph, [v in colours for v in range(fresh)]


def forbidden_ends(graph, start):
    forbidden = set()
    def extend(v, seen, depth):
        if depth in (3, 7):
            forbidden.add(v)
        if depth < 7:
            for w in graph[v] - seen:
                extend(w, seen | {w}, depth+1)
    extend(start, {start}, 0)
    return forbidden


def search(graph, colours, first_colour):
    # Any feasible supergraph has at least one permitted new edge at v.
    # Complete the chosen colour first to expose obstructions using fewer vertices.
    deficient = [v for v, adj in enumerate(graph) if len(adj) < 3]
    if not deficient:
        return True
    v = next((w for w in deficient if colours[w] == first_colour), deficient[0])
    blocked = forbidden_ends(graph, v) | graph[v] | {v}
    for w in range(len(graph)):
        if w in blocked or (colours[v] is not None and colours[w] is not None
                            and colours[v] != colours[w]):
            continue
        graph[v].add(w)
        graph[w].add(v)
        possible = search(graph, colours, first_colour)
        graph[v].remove(w)
        graph[w].remove(v)
        if possible:
            return True
    return False


def verify_vertex_sums():
    cases = 0
    for left, right in combinations_with_replacement(range(2, 12), 2):
        for a, b in product(range(2), repeat=2):
            graph, unrestricted = glue(left, right, a, b, shared_vertices=1)
            assert len(graph) == 2*(left+right)+3
            if search(graph, unrestricted, None):
                raise AssertionError((left, right, a, b))
            cases += 1
    print(f"{cases} vertex sums excluded")


if __name__ == "__main__":
    if sys.argv[1:] == ["--vertex-sum"]:
        verify_vertex_sums()
        raise SystemExit
    extra = sys.argv[1:] == ["--extra-vertex"]
    if sys.argv[1:] and not extra:
        raise SystemExit("usage: python verify_theta_sum_cut.py [--extra-vertex|--vertex-sum]")
    totals = Counter()
    for left, right in combinations_with_replacement(range(2, 9 if extra else 8), 2):
        for a, b in product(range(3), repeat=2):
            graph, colours = glue(left, right, a, b)
            assert len(graph) == 2*(left+right+1)
            assert all(colours[v] != colours[w] for v in range(len(graph)) for w in graph[v])
            if extra:
                graph.append(set())
                colours.append(None)
            totals[search(graph, colours, True)] += 1
    print(dict(totals))
