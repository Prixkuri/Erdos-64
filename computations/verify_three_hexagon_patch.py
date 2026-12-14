"""Complete a six-cycle through the unused edge at each of three midpoints."""


def initial_patch():
    graph = [set() for _ in range(13)]
    paths = ((1, 0, 2), (0, 3),
             (1, 4, 5, 6, 2), (2, 7, 8, 9, 3), (3, 10, 11, 12, 1))
    for path in paths:
        for u, v in zip(path, path[1:]):
            graph[u].add(v)
            graph[v].add(u)
    return tuple(tuple(sorted(row)) for row in graph)


def creates_forbidden_cycle(graph, start, end):
    def walk(v, seen):
        if v == end:
            # A path with d vertices closes to a cycle with d edges.
            return len(seen) in (3, 4, 8, 16)
        if len(seen) >= 16:
            return False
        return any(walk(w, seen | {w}) for w in graph[v] - seen)
    return walk(start, {start})


def possible_extensions(old, midpoint, original_neighbors):
    graph = [set(row) for row in old]

    def visit(path):
        v = path[-1]
        if len(path) == 6:
            # The last vertex is a specified original neighbor of the midpoint.
            yield tuple(tuple(sorted(row)) for row in graph)
            return
        for w in range(len(graph) + 1):
            if w in path:
                continue
            if len(path) == 1 and w in original_neighbors:
                continue
            if len(path) == 5 and w not in original_neighbors:
                continue
            fresh = w == len(graph)
            add = fresh or w not in graph[v]
            if add:
                if len(graph[v]) == 3:
                    continue
                if not fresh and (len(graph[w]) == 3 or creates_forbidden_cycle(graph, v, w)):
                    continue
                if fresh:
                    graph.append(set())
                graph[v].add(w)
                graph[w].add(v)
            yield from visit(path + (w,))
            if add:
                graph[v].remove(w)
                graph[w].remove(v)
                if fresh:
                    graph.pop()

    yield from visit((midpoint,))


def counts():
    patch = initial_patch()
    level = {patch}
    result = [len(level)]
    for midpoint in (5, 8, 11):
        level = {new for old in level
                 for new in possible_extensions(old, midpoint, patch[midpoint])}
        result.append(len(level))
    return result


if __name__ == '__main__':
    result = counts()
    assert result == [1, 26, 12, 0]
    print('States after the three midpoint requirements:', result)
