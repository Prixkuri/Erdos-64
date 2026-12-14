"""Complete a bounded-length two-terminal network by adding open ears."""

from collections import Counter
from functools import lru_cache
from itertools import islice


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(edges):
    graph = [set() for _ in range(max(max(e) for e in edges) + 1)]
    for left, right in edges:
        graph[left].add(right)
        graph[right].add(left)
    return graph


def path_lengths(graph, source, target):
    def walk(path):
        vertex = path[-1]
        if vertex == target:
            yield len(path) - 1
            return
        for neighbor in graph[vertex].difference(path):
            yield from walk(path + (neighbor,))

    return set(walk((source,)))


def longest_route_using(graph, a, b):
    """Temporarily give the prospective ear a single edge."""
    routes = [((0,), False)]
    longest = 0
    while routes:
        path, used = routes.pop()
        v = path[-1]
        if v == 1:
            if used:
                longest = max(longest, len(path) - 1)
            continue
        choices = graph[v]
        if v == a or v == b:
            choices = choices | {b if v == a else a}
        for w in choices.difference(path):
            traversed = (v == a and w == b) or (v == b and w == a)
            routes.append((path + (w,), used or traversed))
    assert longest, (a, b)
    return longest


def ear_options(graph, start, maximum):
    order = len(graph)
    for end in range(order):
        if end == start:
            continue
        old_lengths = path_lengths(graph, start, end)
        remaining = maximum - longest_route_using(graph, start, end) + 1
        for length in range(1, remaining + 1):
            if length == 1 and end in graph[start]:
                continue
            if any(p - length in old_lengths for p in (4, 8, 16)):
                continue
            path = [start, *range(order, order + length - 1), end]
            added = tuple(edge(a, b) for a, b in zip(path, path[1:]))
            yield added


def verify(maximum):
    stats = Counter()

    @lru_cache(None)
    def visit(edges):
        graph = adjacency(edges)
        stats['states'] += 1
        stats['largest_order'] = max(stats['largest_order'], len(graph))
        needs_edge = [v for v, neighbors in enumerate(graph)
                      if len(neighbors) < (2 if v < 2 else 3)]
        if not needs_edge:
            raise AssertionError(('completed network', edges))
        options = None
        for v in needs_edge:
            candidates = ear_options(graph, v, maximum)
            if options is not None:
                candidates = islice(candidates, len(options))
            current = list(candidates)
            if options is None or len(current) < len(options):
                options = current
            if not options:
                break
        stats['extensions'] += len(options)
        for added in options:
            visit(tuple(sorted(edges + added)))

    path = [0, *range(2, maximum + 1), 1]
    visit(tuple(sorted(edge(a, b) for a, b in zip(path, path[1:]))))
    return dict(stats)


if __name__ == '__main__':
    for longest in range(1, 12):
        print(longest, verify(longest))
