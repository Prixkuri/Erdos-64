"""Check cycle obstructions by extending finite subgraphs under metric constraints."""

from collections import deque


FORBIDDEN = (4, 8, 16)


def distances(graph, start):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if w not in distance:
                distance[w] = distance[v] + 1
                queue.append(w)
    return distance


def forbidden_after_edge(graph, start, end):
    maximum = max(FORBIDDEN) - 1
    def walk(v, depth, seen):
        if v == end:
            return depth + 1 in FORBIDDEN
        if depth == maximum:
            return False
        return any(walk(w, depth + 1, seen | {w}) for w in graph[v] - seen)
    return walk(start, 0, {start})


def extensions(graph, colors, start, end, limit, bipartite=True, old_distances=None):
    """All simple paths up to the limit modulo renaming newly introduced vertices."""
    old_vertices = len(graph)
    history = {start: (0, 0)}
    def visit(at, path, remaining, new_edges):
        if remaining == 1:
            targets = [end]
        else:
            targets = [w for w, color in enumerate(colors)
                       if (not bipartite or color != colors[at]) and w != end and w not in path]
            targets.append(len(graph))
        for w in targets:
            fresh = w == len(graph)
            if fresh:
                graph.append(set())
                colors.append(1 - colors[at])
            add = w not in graph[at]
            next_count = new_edges + int(add)
            if old_distances is not None and w < old_vertices:
                # A shortest witness with the fewest new edges is strictly
                # shorter than every old replacement of a segment using new edges.
                if any(old_distances[v][w] <= len(path) - pos and next_count > count
                       for v, (pos, count) in history.items()):
                    continue
            if add and not fresh and forbidden_after_edge(graph, at, w):
                continue
            if add:
                graph[at].add(w)
                graph[w].add(at)
            if remaining == 1:
                yield graph, colors
            else:
                if old_distances is not None and w < old_vertices:
                    history[w] = (len(path), next_count)
                yield from visit(w, path | {w}, remaining - 1, next_count)
                history.pop(w, None)
            if add:
                graph[at].remove(w)
                graph[w].remove(at)
            if fresh:
                graph.pop()
                colors.pop()
    lengths = (range(2 if colors[start] == colors[end] else 1, limit + 1, 2)
               if bipartite else range(1, limit + 1))
    for length in lengths:
        yield from visit(start, {start}, length, 0)


def completions(graph, colors, bipartite, limit, root_only=False, low_roots=()):
    """Candidates for one necessary distance or minimum degree condition."""
    best = None
    distance_rows = [distances(graph, v) for v in range(len(graph))]
    restrict_witness = distance_rows if max(FORBIDDEN) >= 16 else None
    for v in range(len(graph)):
        if root_only and v != 0:
            continue
        for w, distance in distance_rows[v].items():
            if w <= v or distance <= limit:
                continue
            # In the bipartite diameter cases it suffices to check the parity
            # opposite to the diameter; every vertex has a neighbour.
            if bipartite and not root_only and (colors[v] ^ colors[w]) != limit % 2:
                continue
            choices = []
            working = [row.copy() for row in graph]
            for g, c in extensions(working, colors.copy(), v, w, limit, bipartite, restrict_witness):
                choices.append(([row.copy() for row in g], c.copy()))
                if best is not None and len(choices) >= len(best):
                    break
            if not choices:
                return []
            if best is None or len(choices) < len(best):
                best = choices
    if best is not None:
        return best
    for v, row in enumerate(graph):
        if len(row) >= 3 - int(v in low_roots):
            continue
        choices = []
        for w in range(len(graph) + 1):
            fresh = w == len(graph)
            if not fresh and (w == v or (bipartite and colors[v] == colors[w]) or w in row
                              or forbidden_after_edge(graph, v, w)):
                continue
            g = [neighbors.copy() for neighbors in graph]
            c = colors.copy()
            if fresh:
                g.append(set())
                c.append(1 - c[v])
            g[v].add(w)
            g[w].add(v)
            choices.append((g, c))
        if best is None or len(choices) < len(best):
            best = choices
    if best is None:
        raise ValueError("A candidate graph satisfies all distance and degree conditions")
    return best


def close(graph, colors, node_limit, order_limit, bipartite, limit, root_only=False, low_roots=()):
    pending = [(graph, colors)]
    visited = largest = 0
    while pending:
        g, c = pending.pop()
        largest = max(largest, len(g))
        visited += 1
        if visited > node_limit or len(g) > order_limit:
            return False, visited, largest
        pending.extend(completions(g, c, bipartite, limit, root_only, low_roots))
    return True, visited, largest


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=('general3', 'radius2', 'bipartite5', 'general4', 'bipartite6'))
    parser.add_argument('girth', type=int, nargs='*')
    args = parser.parse_args()
    bipartite = args.case.startswith('bipartite')
    radius = args.case == 'radius2'
    diameter = int(args.case[-1])
    limit = diameter - int(bipartite)
    targets = (4, 8) if diameter <= 3 else (4, 8, 16)
    seeds = args.girth or {
        'general3': (3, 5, 6, 7), 'radius2': (2,), 'bipartite5': (6, 10),
        'general4': (3, 5, 6, 7, 9), 'bipartite6': (10, 12),
    }[args.case]
    for size in seeds:
        FORBIDDEN = tuple(sorted(set(targets) | set(range(3, size))))
        if radius:
            graph = [{1}, {0}]
        else:
            graph = [{(v - 1) % size, (v + 1) % size} for v in range(size)]
        colors = [i % 2 for i in range(len(graph))]
        closed, nodes, largest = close(graph, colors, 120000, 36, bipartite, limit, radius)
        print(f'{args.case} seed={size} closed={closed} nodes={nodes} largest={largest}', flush=True)
        if not closed:
            raise SystemExit('Resource limit reached with unexplored branches.')
