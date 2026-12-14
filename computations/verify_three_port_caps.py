"""Search connected replacements with three fixed exterior vertices.

Usage: python verify_three_port_caps.py ORDER XY_MIN XZ_MIN [YZ_MIN]
YZ_MIN defaults to XZ_MIN. All private vertices must have
degree at least three, exterior vertices at least one. Exclude 4, 8, 16.
"""

from itertools import combinations
import sys

from diameter_cycles import distances, forbidden_after_edge


def search(limit, xy_min, xz_min, yz_min=None):
    if yz_min is None:
        yz_min = xz_min
    states = 0

    def complete(graph, distance, branch_length, third):
        nonlocal states
        states += 1
        size = len(graph)
        ports = {0, distance, third}
        requirements = [(0, distance, distance), (0, third, xz_min),
                        (distance, third, yz_min)]
        if branch_length:
            requirements.extend((third, i, branch_length) for i in range(distance + 1))

        # After adding an edge, a shortest path either avoids it or uses it once.
        rows = {u: distances(graph, u) for u in set(ports) | set(range(distance + 1))}

        def allowed(v, w):
            if w in graph[v] or w == v:
                return False
            for s, t, lower in requirements:
                if min(rows[s][v] + rows[t][w], rows[s][w] + rows[t][v]) + 1 < lower:
                    return False
            return not forbidden_after_edge(graph, v, w)

        best = None
        for v, neighbors in enumerate(graph):
            need = (1 if v in ports else 3) - len(neighbors)
            if need <= 0:
                continue
            choices = [w for w in range(size) if allowed(v, w)]
            fresh = limit - size
            if len(choices) + fresh < need:
                return None
            options = [(targets, need - len(targets))
                       for old_count in range(max(0, need - fresh), min(len(choices), need) + 1)
                       for targets in combinations(choices, old_count)]
            if best is None or len(options) < len(best[1]):
                best = (v, options)
        if best is None:
            return [sorted(neighbors) for neighbors in graph], (0, distance, third)

        v, options = best
        for targets, fresh_count in options:
            # Check the combined additions against the same necessary conditions.
            trial = [set(neighbors) for neighbors in graph]
            for w in targets:
                if forbidden_after_edge(trial, v, w):
                    break
                trial[v].add(w)
                trial[w].add(v)
            else:
                new_rows = {u: distances(trial, u) for u in ports}
                if any(new_rows[s][t] < lower for s, t, lower in requirements):
                    continue
                for _ in range(fresh_count):
                    trial[v].add(len(trial))
                    trial.append({v})
                witness = complete(trial, distance, branch_length, third)
                if witness:
                    return witness
        return None

    for d in range(xy_min, limit):
        for j in range((d // 2 if xz_min == yz_min else d) + 1):
            for h in range(limit - d):
                if h + j < xz_min or h + d - j < yz_min:
                    continue
                graph = [set() for _ in range(d + h + 1)]
                for a, b in zip(range(d), range(1, d + 1)):
                    graph[a].add(b)
                    graph[b].add(a)
                third = j
                for b in range(d + 1, d + h + 1):
                    graph[third].add(b)
                    graph[b].add(third)
                    third = b
                witness = complete(graph, d, h, third)
                if witness:
                    return states, witness
    return states, None


if __name__ == "__main__":
    args = [int(a) for a in sys.argv[1:]]
    if len(args) not in (3, 4) or not 3 <= args[0] <= 17:
        sys.exit(__doc__)
    if not (1 <= args[1] < args[0] and 1 <= args[2] < args[0]):
        sys.exit(__doc__)
    if len(args) == 4 and not 1 <= args[3] < args[0]:
        sys.exit(__doc__)
    print(search(*args))
