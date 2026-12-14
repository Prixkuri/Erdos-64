"""Verify the finite port data in ../docs/notes/locally-simple-primitive-walks.zh.md."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def walk_lengths(graph, start, end):
    counts = Counter()
    def visit(v, seen, length):
        if v == end:
            counts[length] += 1
            return
        for w in graph[v] - seen:
            visit(w, seen | {w}, length + 1)
    visit(start, {start}, 0)
    return counts


def main():
    data = Path(__file__).with_name('catalogue-15.json')
    graph = [set(row) for row in json.loads(data.read_text())[0]['adj']]
    assert list(map(len, graph)) == [2] * 3 + [3] * 12
    assert all(v not in row and all(v in graph[w] for w in row) for v, row in enumerate(graph))
    for a, b in combinations(range(3), 2):
        assert min(walk_lengths(graph, a, b)) >= 3
    counts = walk_lengths(graph, 1, 2)
    assert sorted(counts) == list(range(5, 15))
    assert [counts[k] for k in range(5, 15)] == [1, 3, 5, 9, 13, 13, 12, 10, 5, 1]
    value = sum(n * Fraction(2, 3) ** (k + 1) for k, n in counts.items())
    assert value == Fraction(17672000, 14348907) > 1

    lengths = set()
    for v, row in enumerate(graph):
        for w in sorted(x for x in row if x > v):
            graph[v].remove(w)
            graph[w].remove(v)
            lengths.update(k + 1 for k in walk_lengths(graph, v, w))
            graph[v].add(w)
            graph[w].add(v)
    assert 3 in lengths and lengths.isdisjoint({4, 8})

    graph.append({0, 1, 2})
    for port in range(3):
        graph[port].add(15)
    for a, b in combinations(range(16), 2):
        seen = {a, b}
        queue = [next(v for v in range(16) if v not in seen)]
        seen.add(queue[0])
        for v in queue:
            for w in graph[v] - seen:
                seen.add(w)
                queue.append(w)
        assert len(seen) == 16
    print('Cycle lengths:', sorted(lengths), 'F(2/3):', value, 'vertex-pair deletions connected: 120')


if __name__ == '__main__':
    main()
