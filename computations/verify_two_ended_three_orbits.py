"""Small dyadic cycles in width-two periodic graphs with three free abelian orbits."""

from collections import Counter
from itertools import combinations
from verify_heisenberg_small_lattices import has_cycle


def edge_classes(h):
    radius = 2 // h
    return [(i,j,u,v) for i in range(3) for j in range(i,3)
            for u in range(-radius,radius+1) for v in range(h)
            if i<j or u>0 or u==0 and v]


def terminal_masks(edges):
    # The connected orbit quotient admits a two-edge spanning tree, made identity by relabeling.
    initial = sum(1 << edges.index((a,b,0,0)) for a,b in ((0,1),(1,2)))
    seen, terminals = set(), set()
    def fill(mask):
        if mask in seen:
            return
        seen.add(mask)
        for i in range(3):
            choices = []
            degree = 0
            for j,(s,t,u,v) in enumerate(edges):
                if i not in (s,t):
                    continue
                weight = 1 + int(s == t and u != 0)
                if mask & (1 << j):
                    degree += weight
                else:
                    choices.append((j,weight))
            if degree >= 3:
                continue
            for k in range(1,4-degree):
                for items in combinations(choices,k):
                    total = degree + sum(w for j,w in items)
                    if total >= 3 and total - min(w for j,w in items) < 3:
                        fill(mask | sum(1 << j for j,w in items))
            return
        terminals.add(mask)
    fill(initial)
    return terminals


def finite_interval(h, edges, mask, radius):
    def idx(x,v,i):
        return ((x+radius)*h+v)*3+i
    graph = [set() for _ in range(3*h*(2*radius+1))]
    for q,(i,j,u,w) in enumerate(edges):
        if not mask & (1 << q):
            continue
        for x in range(-radius,radius+1):
            if not -radius <= x+u <= radius:
                continue
            for v in range(h):
                a,b = idx(x,v,i),idx(x+u,(v+w)%h,j)
                assert a != b
                graph[a].add(b)
                graph[b].add(a)
    return [sorted(row) for row in graph]


def main():
    for h in (1,2):
        edges = edge_classes(h)
        outcomes = Counter()
        unresolved = []
        for mask in sorted(terminal_masks(edges)):
            graph = finite_interval(h,edges,mask,6)
            for k in (4,8,16):
                if has_cycle(graph,k):
                    outcomes[k] += 1
                    break
            else:
                unresolved.append(mask)
        print("torsion",h,"certified",dict(outcomes),"remaining",unresolved,flush=True)
        assert not unresolved


if __name__ == "__main__":
    main()
