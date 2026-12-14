"""Exclude locally injective images of a 5-by-4 hexagonal patch in a
simple graph of girth at least six with no 8- or 16-cycle.
Only identifications between the twenty patch vertices are considered.
"""

from collections import deque
from functools import lru_cache
from itertools import combinations


def hex_patch():
    graph = [set() for _ in range(20)]
    for y in range(4):
        for x in range(5):
            vertex = 5 * y + x
            adjacent = []
            if x + 1 < 5:
                adjacent.append(vertex + 1)
            if y + 1 < 4 and x % 2 == y % 2:
                adjacent.append(vertex + 5)
            for neighbor in adjacent:
                graph[vertex].add(neighbor)
                graph[neighbor].add(vertex)
    return graph


def close_pairs(graph, radius=5):
    pairs = set()
    for start in range(len(graph)):
        distance = {start: 0}
        queue = deque([start])
        while queue:
            vertex = queue.popleft()
            if distance[vertex] == radius:
                continue
            for neighbor in graph[vertex] - distance.keys():
                distance[neighbor] = distance[vertex] + 1
                queue.append(neighbor)
                pairs.add(tuple(sorted((start, neighbor))))
    return pairs


def forbidden_cycles(graph, lengths=(3, 4, 5, 8, 16)):
    longest = max(lengths)
    def visit(start, path):
        end = path[-1]
        if len(path) in lengths and start in graph[end] and path[1] < end:
            yield tuple(path)
        if len(path) < longest:
            for neighbor in sorted(graph[end]):
                if neighbor > start and neighbor not in path:
                    yield from visit(start, path + [neighbor])

    for start in sorted(graph):
        yield from visit(start, [start])


def prove_exclusion():
    patch = hex_patch()
    incompatible = close_pairs(patch)

    @lru_cache(maxsize=None)
    def impossible(labels):
        quotient = {label: set() for label in labels}
        for vertex, neighbors in enumerate(patch):
            quotient[labels[vertex]].update(labels[other] for other in neighbors)
        blocked = {tuple(sorted((labels[a], labels[b]))) for a, b in incompatible}

        # Every obstruction listed here must identify at least one pair.
        # Pick the one with the fewest allowed pairs for a shorter proof tree.
        best = None
        for obstruction in forbidden_cycles(quotient):
            choices = [pair for pair in combinations(sorted(obstruction), 2)
                       if pair not in blocked]
            if not choices:
                return True
            if best is None or len(choices) < len(best):
                best = choices
        if best is None:
            raise AssertionError(f"surviving quotient: {labels}")
        for keep, merge in best:
            smaller = tuple(keep if label == merge else label for label in labels)
            impossible(smaller)
        return True

    impossible(tuple(range(len(patch))))
    print(f"patch vertices=20; all {impossible.cache_info().misses} partitions excluded")


if __name__ == "__main__":
    prove_exclusion()
