"""Check a treewidth-three two-port witness and the graph obtained by closing its ports."""
import argparse
from collections import Counter, deque
from itertools import combinations
import json
from pathlib import Path


def verify(path):
    data = json.loads(path.read_text())
    n = data['order']
    adj = {v: set() for v in range(n)}
    for u, v in data['edges']:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    s, t = sorted(v for v in adj if len(adj[v]) == 2)
    assert min(map(len, adj.values())) == 2
    queue = deque([s])
    distance = {s: 0}
    while queue:
        v = queue.popleft()
        for w in adj[v] - distance.keys():
            distance[w] = distance[v]+1
            queue.append(w)
    assert len(distance) == n and distance[t] >= 16

    # Fill each eliminated bag into a clique. The resulting order certifies
    # this width even though the choice of the order is only a heuristic.
    fill = {v: row.copy() for v, row in adj.items()}
    width = 0
    while fill:
        def score(v):
            row = fill[v]
            return sum(i not in fill[j] for i,j in combinations(row, 2)), len(row), v
        v = min(fill, key=score)
        bag = fill.pop(v)
        width = max(width,len(bag))
        for w in bag:
            fill[w].discard(v)
            fill[w].update(bag-{w})
    assert width <= 3

    adj[s].add(t)
    adj[t].add(s)
    assert min(map(len,adj.values())) >= 3
    for start in adj:
        seen = {start}
        def extend(v, length):
            if length in (3,7,15):
                assert start not in adj[v], f'Found a {length+1}-cycle'
            if length == 15:
                return
            for w in adj[v]:
                if w > start and w not in seen:
                    seen.add(w)
                    extend(w,length+1)
                    seen.remove(w)
        extend(start,0)
    print(f'{path.name}: n={n}, e={sum(map(len,adj.values()))//2}, closure degree '
          f'counts={sorted(Counter(map(len,adj.values())).items())}, two-port width '
          f'bound={width}, distance={distance[t]}, no 4-, 8-, or 16-cycle after closure')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graphs', nargs='*', type=Path,
                        default=[Path('tw3-close105.json'),Path('tw3-cubic-min.json')])
    for path in parser.parse_args().graphs:
        verify(path)
