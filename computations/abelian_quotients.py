"""Prove dyadic cycle bounds for abelian covers by branching on new relations."""

import argparse
import json
from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path


def echelon(rows):
    """Row Hermite form. Only sign changes, swaps and integral row additions are used."""
    rows = [list(row) for row in rows if any(row)]
    if not rows:
        return ()
    level = 0
    for col in range(len(rows[0])):
        while True:
            options = [i for i in range(level, len(rows)) if rows[i][col]]
            if not options:
                break
            pivot = min(options, key=lambda i: abs(rows[i][col]))
            rows[level], rows[pivot] = rows[pivot], rows[level]
            if rows[level][col] < 0:
                rows[level] = [-x for x in rows[level]]
            for i in range(len(rows)):
                if i != level:
                    q = rows[i][col] // rows[level][col]
                    if q:
                        rows[i] = [x - q*y for x, y in zip(rows[i], rows[level])]
            if not any(row[col] for row in rows[level+1:]):
                level += 1
                break
    return tuple(tuple(row) for row in rows[:level])


def normal(v, basis):
    for row in basis:
        p = next(i for i, x in enumerate(row) if x)
        q = v[p] // row[p]
        if q:
            v = tuple(x - q*y for x, y in zip(v, row))
    return v


def base_edges(name):
    if name == 'k23':
        return [(0,4),(4,1),(0,2),(0,3),(1,2),(1,3)]
    if name == 'k4':
        return list(combinations(range(4), 2))
    if name == 'k33':
        return [(i,j) for i in range(3) for j in range(3,6)]
    if name == 'prism':
        return [(0,1),(1,2),(0,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5)]
    if name == 'cube':
        return [(i,i^b) for i in range(8) for b in (1,2,4) if i<i^b]
    if name == 'ladder4':
        return ([(i+j,i+1+j) for j in (0,5) for i in range(4)]
                + [(i,i+5) for i in range(5)])
    if name == 'haar013':
        return [(i, 7+j) for i in range(8) for j in (i, i+1, i+3)
                if 1 <= j <= 8]
    if name == 'threesquares':
        return ([(4*i+j, 4*i+2+k) for i in range(3) for j in range(2) for k in range(2)]
                + [(4*i+j, 4*(i+1)+2+j) for i in range(2) for j in range(2)])
    if name == 'threetriangles':
        return ([(6*i+j,6*i+(j+1)%3) for i in range(3) for j in range(3)]
                + [(6*i+j,6*i+3+j) for i in range(3) for j in range(3)]
                + [(6*i+3+j,6*(i+1)+3+j) for i in range(2) for j in range(3)])
    if name in ('splitstrip2','splitstrip3'):
        k, n = (2, 6) if name == 'splitstrip2' else (3, 9)
        return ([(i,i+1) for i in range(n-1)] + [(n+i,n+i+k) for i in range(n-k)]
                + [(i,n+i) for i in range(n)])
    if name == 'alternating4':
        edges = [(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)]
        return [edge for i, (u,v) in enumerate(edges,4) for edge in ((u,i),(i,v))]
    if name == 'wagner':
        return [(i,(i+1)%8) for i in range(8)] + [(i,i+4) for i in range(4)]
    raise ValueError(name)


def voltages(edges):
    order = max(max(e) for e in edges) + 1
    rank = len(edges) - order + 1
    labels = list(range(order))
    rows = [[] for _ in labels]
    index = 0
    for a, b in edges:
        vector = [0]*rank
        if labels[a] != labels[b]:
            old = labels[b]
            labels = [labels[a] if c == old else c for c in labels]
        else:
            vector[index] = 1
            index += 1
        rows[a].append((b, tuple(vector)))
        rows[b].append((a, tuple(-v for v in vector)))
    assert index == rank
    return rows, (0,)*rank


def witness(rows, zero, basis, lengths):
    @cache
    def neighbors(v):
        i, pos = v
        return [(j, normal(tuple(a+b for a,b in zip(pos, delta)), basis))
                for j, delta in rows[i]]

    def halves(path, remaining):
        if not remaining:
            yield tuple(path)
            return
        for v in neighbors(path[-1]):
            if v not in path:
                path.append(v)
                yield from halves(path, remaining - 1)
                path.pop()

    for length in lengths:
        for root in range(len(rows)):
            buckets = defaultdict(list)
            for path in halves([(root, zero)], length//2):
                inside = set(path[1:-1])
                for prior in buckets[path[-1]]:
                    if inside.isdisjoint(prior[1:-1]):
                        return path + prior[-2:0:-1]
                buckets[path[-1]].append(path)
    raise ValueError(f'No witness within requested lengths for {basis}')


def prove(name, lengths):
    rows, zero = voltages(base_edges(name))
    records = {}
    def visit(basis):
        if basis in records:
            return
        cycle = witness(rows, zero, basis, lengths)
        records[basis] = [i for i, _ in cycle]
        for (i, a), (j, b) in combinations(cycle, 2):
            if i == j:
                child = echelon(basis + (tuple(u-v for u,v in zip(a,b)),))
                assert child != basis
                visit(child)
    visit(())
    result = [{'basis': basis, 'cycle': word} for basis,word in records.items()]
    return {'edges': base_edges(name), 'nodes': result}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', choices=['k23','k4','k33','prism','cube','ladder4','haar013','threesquares',
                                         'threetriangles','splitstrip2','splitstrip3','alternating4','wagner'])
    parser.add_argument('--max-length', type=int, default=16, choices=[4,8,16,32])
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    proof = prove(args.base, [k for k in (4,8,16,32) if k<=args.max_length])
    if args.output:
        args.output.write_text(json.dumps(proof), encoding='utf-8')
    print(args.base, len(proof['nodes']), sorted({len(n['cycle']) for n in proof['nodes']}))
