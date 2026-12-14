"""Two finite checks for the circumference bound and one sharpness check."""

from collections import Counter
from itertools import combinations, permutations


def endpoint_search(order):
    path = {frozenset((v, v + 1)) for v in range(order - 1)}
    seen = set()

    def check(edges):
        key = frozenset(edges)
        if key in seen:
            return
        seen.add(key)
        adj = [{u for u in range(order) if frozenset((u, v)) in edges}
               for v in range(order)]

        def ends(v, visited):
            if len(visited) == order:
                yield v
            for w in adj[v] - visited:
                yield from ends(w, visited | {w})

        def allowed(v, w):
            return not any(adj[u] & adj[w] for u in adj[v])

        # A realizable graph must add an edge at every deficient endpoint.
        options = []
        for v in sorted(set(ends(order - 1, {order - 1}))):
            if len(adj[v]) < 3:
                choices = {w for w in range(order) if w != v and w not in adj[v]
                           and allowed(v, w)}
                options.append((len(choices), v, sorted(choices)))
        if not options:
            raise AssertionError(f'Possible prefix: {edges}')
        _, v, choices = min(options)
        for w in choices:
            check(edges | {frozenset((v, w))})

    check(path)
    return len(seen)


def full_eight_vertex_check():
    # Independent chord enumeration, 4-cycle test, and Hamilton path search.
    adj = [{u for u in range(8) if abs(v - u) == 1} for v in range(8)]
    chords = [(u, v) for u, v in combinations(range(8), 2) if v > u + 1]
    histogram = Counter()

    def enumerate_chords(i):
        if i == len(chords):
            ends = set()
            for tail in permutations(range(7)):
                path = (7,) + tail
                if all(v in adj[u] for u, v in zip(path, tail)):
                    ends.add(path[-1])
            histogram[min(len(adj[v]) for v in ends)] += 1
            return
        enumerate_chords(i + 1)
        u, v = chords[i]
        adj[u].add(v)
        adj[v].add(u)
        if all(len(adj[a] & adj[b]) <= 1 for a, b in combinations(range(8), 2)):
            enumerate_chords(i + 1)
        adj[u].remove(v)
        adj[v].remove(u)

    enumerate_chords(0)
    return histogram


def petersen_spectrum():
    # Vertices are pairs from a 5-set; two different pairs are adjacent if disjoint.
    pairs = list(combinations(range(5), 2))
    adj = [{i for i, p in enumerate(pairs) if set(p).isdisjoint(q)} for q in pairs]
    assert all(len(row) == 3 for row in adj)
    lengths = set()

    def walk(start, v, visited):
        if len(visited) >= 3 and start in adj[v]:
            lengths.add(len(visited))
        for w in adj[v] - visited:
            if w > start:
                walk(start, w, visited | {w})

    for start in range(len(pairs)):
        walk(start, start, {start})
    return sorted(lengths)


if __name__ == '__main__':
    counts = [endpoint_search(n) for n in range(4, 9)]
    histogram = full_eight_vertex_check()
    spectrum = petersen_spectrum()
    assert counts == [2, 3, 6, 10, 21]
    assert histogram == {1: 76, 2: 271}
    assert spectrum == [5, 6, 8, 9]
    print('Endpoint search, orders 4 through 8:', counts)
    print('All 4-cycle-free graphs on a fixed 8-point path:', sum(histogram.values()))
    print('Minimum degree over possible free endpoints:', sorted(histogram.items()))
    print('Petersen cycle lengths:', spectrum)
