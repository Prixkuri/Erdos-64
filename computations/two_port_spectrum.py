"""Compute complete simple-cycle and terminal-path length sets of a two-port edge list."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from treewidth_three import normalize, trace


@lru_cache(maxsize=65536)
def combined_shape(a, b):
    edges = [e for p in a+b for e in zip(p, p[1:])]
    return trace(edges)


@lru_cache(maxsize=65536)
def sum_lengths(a, b):
    result = 0
    while a:
        bit = a & -a
        result |= b << (bit.bit_length()-1)
        a -= bit
    return result


def spectrum(n, edges):
    adj = {v: set() for v in range(n)}
    for u, v in edges:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    terminals = {v for v in adj if len(adj[v]) == 2}
    assert len(terminals) == 2 and all(len(row) >= 2 for row in adj.values())
    fill = {v: row.copy() for v, row in adj.items()}
    pending = {v: [] for v in adj}
    cycles = 0
    width = 0

    def merge(left, right):
        nonlocal cycles
        output = {}
        for a, la in left.items():
            for b, lb in right.items():
                s = combined_shape(a, b)
                if s is None:
                    continue
                lengths = sum_lengths(la, lb)
                if s == 'cycle':
                    cycles |= lengths
                else:
                    output[s] = output.get(s, 0) | lengths
        return output

    order = []
    while set(fill) != terminals:
        def score(v):
            neighbors = fill[v]
            return sum(y not in fill[x] for x, y in combinations(neighbors, 2)), len(neighbors), v
        v = min(set(fill)-terminals, key=score)
        boundary = fill.pop(v)
        order.append((v, boundary))
        width = max(width, len(boundary))
        for x in boundary:
            fill[x].discard(v)
            fill[x].update(boundary-{x})
    position = {v: i for i, v in enumerate([v for v, _ in order]+sorted(terminals))}
    for v, boundary in order:
        result = {(): 1}
        for source in pending[v]:
            result = merge(result, source)
        for w in adj[v] & boundary:
            result = merge(result, {(): 1, normalize(((v, w),)): 2})
        smaller = {}
        for shape, lengths in result.items():
            if any(v in (p[0], p[-1]) for p in shape):
                continue
            new = normalize(tuple(tuple(x for x in p if x != v) for p in shape))
            smaller[new] = smaller.get(new, 0) | lengths
        if boundary:
            pending[min(boundary, key=position.get)].append(smaller)
    s, t = sorted(terminals)
    result = {(): 1}
    for source in pending[s]+pending[t]:
        result = merge(result, source)
    if t in adj[s]:
        result = merge(result, {(): 1, ((s, t),): 2})
    def decode(bits):
        return [i for i in range(bits.bit_length()) if bits >> i & 1]
    return width, decode(cycles), decode(result.get(((s, t),), 0))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph', type=Path)
    data = json.loads(parser.parse_args().graph.read_text())
    width, cycles, paths = spectrum(data['order'], data['edges'])
    print('Elimination width with both terminals retained:', width)
    print('Simple cycle lengths:', cycles)
    print('Simple terminal path lengths:', paths)
