"""Check a closed surface embedding and its dyadic cycle lengths."""

from collections import Counter, defaultdict
from itertools import pairwise


ODD_CYCLES = [
    (25, 1, 27, 2, 29, 10, 39, 12, 41, 14, 33),
    (4, 31, 3, 32, 13),
    (5, 34, 6),
    (0, 26, 7, 36, 15, 44, 16, 35, 8),
]
FACES = [
    (0,25,1,28,7,26), (1,27,2,30,9,28), (2,29,3,32,11,30),
    (2,27,8,37,10,29), (3,29,10,39,12,31), (4,31,12,41,14,33),
    (5,26,7,36,15,34), (6,34,15,44,16,35), (7,28,9,38,17,36),
    (8,35,16,45,18,37), (9,30,11,40,19,38), (10,37,18,47,20,39),
    (11,32,13,42,21,40), (12,39,20,48,24,41), (14,43,22,46,24,41),
    (15,36,17,46,22,44), (16,44,22,43,23,45), (17,38,19,48,24,46),
    (18,47,21,42,23,45), (19,48,20,47,21,40),
    (13,32,3,31,4,33,14,43,23,42), (6,34,5,26,0,25,1,27,8,35),
]


def connected(adjacency):
    seen = {next(iter(adjacency))}
    stack = list(seen)
    while stack:
        for v in adjacency[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(adjacency)


def verify():
    incidences = Counter()
    graph = defaultdict(set)
    links = defaultdict(lambda: defaultdict(list))
    for face in FACES:
        assert len(face) == len(set(face))
        for u, v in pairwise(face + face[:1]):
            assert (u < 25) != (v < 25)
            incidences[tuple(sorted((u, v)))] += 1
            graph[u].add(v)
            graph[v].add(u)
        for i, v in enumerate(face):
            a, b = face[i-1], face[(i+1) % len(face)]
            links[v][a].append(b)
            links[v][b].append(a)
    assert set(incidences.values()) == {2} and connected(graph)
    for v, link in links.items():
        assert set(link) == graph[v] and connected(link)
        assert all(len(walks) == 2 for walks in link.values())
    assert (len(graph), len(incidences), len(FACES)) == (49, 70, 22)
    assert Counter(map(len, graph.values())) == {2: 7, 3: 42}
    counts, witness = count_cycles(graph)
    assert counts[4] == counts[8] == 0 and counts[16] == 1075
    print(f"V=49 E=70 F=22 Euler=1; C4=0 C8=0 C16={counts[16]}")
    print("one 16-cycle:", *witness[16])

    used = set()
    for path in ODD_CYCLES:
        assert len(path) % 2 == 1 and len(set(path)) == len(path)
        assert used.isdisjoint(path)
        used.update(path)
        assert all(v in graph[u] for u, v in pairwise(path))
        u, v = path[0], path[-1]
        assert (u < 25) == (v < 25) and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    assert Counter(map(len, graph.values())) == {3: 48, 4: 1}
    counts, _ = count_cycles(graph)
    assert counts[4] == counts[8] == 0 < counts[16]
    print(f"completion: V=49 E=74 C4=0 C8=0 C16={counts[16]}; four disjoint odd cycles")


def count_cycles(graph):
    counts = Counter()
    witness = {}

    def extend(path, visited):
        start, last = path[0], path[-1]
        if len(path) in (4, 8, 16) and start in graph[last] and path[1] < last:
            counts[len(path)] += 1
            witness.setdefault(len(path), tuple(path))
        if len(path) < 16:
            for v in sorted(graph[last]):
                if v > start and v not in visited:
                    extend(path + [v], visited | {v})

    for start in sorted(graph):
        extend([start], {start})
    return counts, witness


if __name__ == "__main__":
    verify()
