"""Verify dyadic cycles in every open strip of widths at most eight."""

from collections import Counter
from itertools import permutations


def cycle_type(permutation):
    seen = set()
    lengths = []
    for vertex in range(len(permutation)):
        if vertex in seen:
            continue
        length = 0
        while vertex not in seen:
            seen.add(vertex)
            vertex = permutation[vertex]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths))


def open_strip(rows):
    width = len(rows[0])
    graph = [set() for _ in range(2 * width * len(rows))]

    def connect(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for j, permutation in enumerate(rows):
        for i, target in enumerate(permutation):
            left = 2 * (j * width + i)
            connect(left, left + 1)
            connect(left, 2 * (j * width + target) + 1)
            if j + 1 < len(rows):
                connect(left, left + 2 * width + 1)
    return graph


def cycle(graph, length):
    def extend(path):
        if len(path) == length:
            return path if path[0] in graph[path[-1]] else None
        for vertex in graph[path[-1]]:
            if vertex <= path[0] or vertex in path:
                continue
            found = extend(path + (vertex,))
            if found:
                return found
        return None

    for root in range(len(graph)):
        result = extend((root,))
        if result:
            assert len(set(result)) == length
            assert all(v in graph[u] for u, v in zip(result, result[1:] + result[:1]))
            return result
    return None


def verify(width):
    allowed = []
    representatives = {}
    for permutation in permutations(range(width)):
        lengths = cycle_type(permutation)
        if any(k in (1, 2, 4, 8) for k in lengths):
            continue
        allowed.append(permutation)
        representatives[lengths] = permutation
    pending = [(p,) for p in representatives.values()]
    for row_count in (2, 3):
        counts = Counter()
        unresolved = []
        for prefix in pending:
            for p in allowed:
                rows = prefix + (p,)
                graph = open_strip(rows)
                for length in (4, 8, 16):
                    if cycle(graph, length):
                        counts[length] += 1
                        break
                else:
                    unresolved.append(rows)
        print(width, row_count, sorted(counts.items()), 'unresolved', len(unresolved))
        if not unresolved:
            return
        pending = unresolved
    raise AssertionError('Unresolved three-row strip')


if __name__ == '__main__':
    for width in range(3, 9):
        verify(width)
