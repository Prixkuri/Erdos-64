"""Extend a triangle using the requirement of two hexagons through each edge."""

from itertools import islice

from diameter_cycles import forbidden_after_edge


def extra_hexagons(graph, start, end):
    """Add a second route of length five, up to renaming new vertices."""
    def extend(path, steps, added):
        at = path[-1]
        if steps == 1:
            candidates = [end]
        else:
            candidates = [i for i in range(len(graph) + 1) if i not in path and i != end]
        for target in candidates:
            fresh = target == len(graph)
            new_edge = fresh or target not in graph[at]
            if new_edge:
                if len(graph[at]) == 3 or (not fresh and len(graph[target]) == 3):
                    continue
                if not fresh and forbidden_after_edge(graph, at, target):
                    continue
                if fresh:
                    graph.append(set())
                graph[at].add(target)
                graph[target].add(at)
            if steps > 1:
                yield from extend(path + [target], steps - 1, added or new_edge)
            elif added or new_edge:
                yield tuple(tuple(sorted(row)) for row in graph)
            if new_edge:
                graph[at].remove(target)
                graph[target].remove(at)
                if fresh:
                    graph.pop()

    yield from extend([start], 5, False)


def count_hexagons(graph, start, end):
    def paths(here, remaining, seen):
        if remaining == 1:
            return int(end in graph[here])
        return sum(paths(v, remaining - 1, seen | {v})
                   for v in graph[here] - seen - {end})
    return paths(start, 5, {start})


def prove():
    visited = set()

    def check(key):
        if key in visited:
            return
        visited.add(key)
        graph = [set(row) for row in key]
        near = {0, 1, 2} | graph[0] | graph[1] | graph[2]
        best = None
        for a, neighbors in enumerate(graph):
            for b in sorted(neighbors):
                if b <= a or (a not in near and b not in near) or count_hexagons(graph, a, b) >= 2:
                    continue
                candidates = extra_hexagons([row.copy() for row in graph], a, b)
                options = list(islice(candidates, len(best))) if best is not None else list(candidates)
                if not options:
                    return
                if best is None or len(options) < len(best):
                    best = options
        for a in sorted(near):
            if len(graph[a]) == 3:
                continue
            choices = []
            for b in range(len(graph) + 1):
                fresh = b == len(graph)
                if not fresh and (a == b or b in graph[a] or len(graph[b]) == 3
                                  or forbidden_after_edge(graph, a, b)):
                    continue
                if fresh:
                    graph.append(set())
                graph[a].add(b)
                graph[b].add(a)
                choices.append(tuple(tuple(sorted(row)) for row in graph))
                graph[a].remove(b)
                graph[b].remove(a)
                if fresh:
                    graph.pop()
            if not choices:
                return
            if best is None or len(choices) < len(best):
                best = choices
        if best is None:
            raise ValueError(key)
        for candidate in best:
            check(candidate)

    check(((1, 2), (0, 2), (0, 1)))
    return len(visited)


if __name__ == '__main__':
    print(f'All {prove()} partial graphs containing a triangle excluded.')
