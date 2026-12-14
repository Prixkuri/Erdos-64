"""Search for three internally disjoint dyadic paths in a voltage graph."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import prod
from random import Random

from abelian_quotients import normal


def theta(rows, zero, basis, words=False, roots=None):
    alive=set(range(len(rows)))
    while leaves:={i for i in alive if sum(j in alive for j,_ in rows[i])<2}:
        alive-=leaves
    rows=[[(j,v) for j,v in r if j in alive] if i in alive else [] for i,r in enumerate(rows)]
    sources=range(len(rows)) if roots is None else roots
    @cache
    def neighbors(v):
        u, pos = v
        return [(w, normal(tuple(x+y for x, y in zip(pos,d)), basis))
                for w,d in rows[u]]

    for d in (2,4,8,16):
        for src in sources:
            root = (src,zero)
            if len(neighbors(root)) < 3:
                continue
            ids = {}
            bins = defaultdict(lambda:[[],[],[]])

            def bit(v):
                return 1 << ids.setdefault(v,len(ids))

            def visit(path,mask,first):
                end = path[-1]
                if len(path) == d+1:
                    inside = mask ^ bit(root) ^ bit(end)
                    buckets = bins[end]
                    for a,pa in buckets[(first+1)%3]:
                        if a & inside:
                            continue
                        for b,pb in buckets[(first+2)%3]:
                            if not b & (a|inside):
                                paths = [pa,pb,path]
                                vertices = set().union(*paths)
                                assert len(vertices) == 3*d-1
                                assert all(p[0] == root and p[-1] == end and len(p)==d+1 for p in paths)
                                assert all(v in neighbors(u) for p in paths for u,v in zip(p,p[1:]))
                                return (d, vertices, [[v[0] for v in p] for p in paths]) if words else (d,vertices)
                    buckets[first].append((inside,path))
                    return
                for v in neighbors(end):
                    mv = bit(v)
                    if not mv & mask:
                        result = visit((*path,v),mask|mv,first)
                        if result:
                            return result

            for i,v in enumerate(neighbors(root)):
                result = visit((root,v),bit(root)|bit(v),i)
                if result:
                    return result
    random = Random(2289)
    for d,src in product((32,64,128),sources):
        if len(basis)==len(zero) and len(alive)*prod(row[i] for i,row in enumerate(basis)) < 3*d-1:
            continue
        root = (src, zero)
        starts = neighbors(root)
        if len(starts) < 3:
            continue
        bins = defaultdict(lambda:[[],[],[]])
        ids = {}
        def bit(v):
            return 1 << ids.setdefault(v,len(ids))
        for sample in range(40000):
            first=sample%3
            path=[root,starts[first]]
            used=set(path)
            while len(path)<d+1:
                choices=[v for v in neighbors(path[-1]) if v not in used]
                if not choices:
                    break
                v=random.choice(choices)
                used.add(v)
                path.append(v)
            if len(path)!=d+1:
                continue
            inside=sum(bit(v) for v in path[1:-1])
            end=path[-1]
            buckets=bins[end]
            for a,pa in buckets[(first+1)%3]:
                if a & inside:
                    continue
                for b,pb in buckets[(first+2)%3]:
                    if not b & (a|inside):
                        paths=(pa,pb,path)
                        points=set().union(*paths)
                        assert len(points)==3*d-1
                        assert all(p[0]==root and p[-1]==end and len(p)==d+1 for p in paths)
                        assert all(v in neighbors(u) for p in paths for u,v in zip(p,p[1:]))
                        return (d, points, [[v[0] for v in p] for p in paths]) if words else (d,points)
            buckets[first].append((inside,path))
    raise ValueError(f'no dyadic theta found for {basis}')
