"""Exclude thin distance layers with two ports and all other degrees at least three."""

from itertools import combinations, combinations_with_replacement


def layer_profiles(distance):
    base = [1] + [2] * (distance - 1) + [1, 0, 0]
    yield base
    for extra in (1, 2):
        for places in combinations_with_replacement(range(1, len(base)), extra):
            profile = base.copy()
            for level in places:
                profile[level] += 1
            if profile[-2] or not profile[-1]:
                yield profile


def admits_graph(profile, distance):
    layers = [level for level, size in enumerate(profile) for _ in range(size)]
    n = len(layers)
    target = layers.index(distance)
    degree = [3] * n
    degree[0] = degree[target] = 2
    neighbors = [set() for _ in layers]
    forbidden = {p - 1 for p in (4, 8, 16, 32) if p <= n}

    def forbidden_path(vertex, end, seen, length):
        if vertex == end:
            return length in forbidden
        if not forbidden or length >= max(forbidden):
            return False
        return any(forbidden_path(v, end, seen | {v}, length + 1)
                   for v in neighbors[vertex] - seen)

    def complete(vertex):
        if vertex == n:
            return True
        if vertex and not any(layers[u] == layers[vertex] - 1 for u in neighbors[vertex]):
            return False
        options = [v for v in range(vertex + 1, n) if layers[v] <= layers[vertex] + 1]
        missing = max(0, degree[vertex] - len(neighbors[vertex]))
        for size in range(missing, len(options) + 1):
            for choice in combinations(options, size):
                added = []
                for v in choice:
                    if forbidden_path(vertex, v, {vertex}, 0):
                        break
                    neighbors[vertex].add(v)
                    neighbors[v].add(vertex)
                    added.append(v)
                else:
                    if complete(vertex + 1):
                        return True
                for v in added:
                    neighbors[vertex].remove(v)
                    neighbors[v].remove(vertex)
        return False

    return complete(0)


if __name__ == "__main__":
    profiles = 0
    for distance in range(1, 13):
        for profile in layer_profiles(distance):
            profiles += 1
            if admits_graph(profile, distance):
                raise SystemExit(f"Surviving layers at distance {distance}: {profile}")
    print(f"Excluded all {profiles} layer profiles.")
