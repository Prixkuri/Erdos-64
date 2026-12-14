"""Standalone certificate for a 370-vertex cubic graph with no 4,8,16,32 cycles.
Run with Python 3, no dependencies. Uses Garcia arXiv:2609.04686, Lemma 3.2.
"""
from itertools import combinations
from pathlib import Path

# Sorted-neighbour index of attachment u, plus 3 for a large block.
choices = [1,5,0,5,3,1,4,5,2,2,4,4,4,3,0,5,5,4,1,3,3,2,5,3,2,5,5,3,4,1]
forbidden = {4,8,16,32}

def graph(n, edges):
    a = [set() for _ in range(n)]
    for x,y in edges:
        assert x != y and y not in a[x]
        a[x].add(y); a[y].add(x)
    return a

def cycles(a, limit):
    for s in range(len(a)):
        def walk(p):
            if len(p)>=3 and s in a[p[-1]] and p[1]<p[-1]:
                yield tuple(p)
            if len(p)<limit:
                for x in sorted(a[p[-1]]):
                    if x>s and x not in p:
                        yield from walk(p+[x])
        yield from walk([s])

def lengths(a,s,t):
    def walk(p):
        if p[-1]==t:
            yield len(p)-1
        else:
            for x in a[p[-1]]-set(p):
                yield from walk(p+[x])
    return set(walk([s]))

# Gadget vertex labels u,v,w,a,b,c,d = 0,1,2,3,4,5,6.
e7 = [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
e15 = e7+[(x+7,y+7) for x,y in e7]+[(1,8),(2,14),(14,9)]
gadgets = [(7,e7,(0,1,2)),(15,e15,(14,7,0))]
minima=[]
for n,e,ports in gadgets:
    a=graph(n,e)
    assert all(len(a[i])==(2 if i in ports else 3) for i in range(n))
    spectrum={len(c) for c in cycles(a,n)}
    assert not spectrum & forbidden
    pmin={frozenset((i,j)):min(lengths(a,i,j)) for i,j in combinations(ports,2)}
    minima.append(pmin)
    print('Gadget',n,'cycle spectrum',sorted(spectrum),'minimum port distances',pmin)

base_edges=[(i,(i+1)%30) for i in range(30)]
base_edges += [((x+6*t)%30,(y+6*t)%30) for t in range(5) for x,y in [(29,12),(28,7),(26,3)]]
b=graph(30,base_edges)
assert all(len(x)==3 for x in b)
assert sum(c<3 for c in choices)==10
# Construct explicit edge list, matching each incident base edge to its port.
ports_for=[]; offsets=[]; edges=[]; count=0
for i,c in enumerate(choices):
    n,e,p=gadgets[c//3]; offsets.append(count)
    neigh=sorted(b[i]); u=neigh.pop(c%3)
    ports_for.append(dict(zip([u]+neigh,p)))
    edges.extend((count+x,count+y) for x,y in e); count+=n
for x,y in base_edges:
    edges.append((offsets[x]+ports_for[x][y],offsets[y]+ports_for[y][x]))
a=graph(count,edges)
assert count==370 and len(edges)==555 and all(len(x)==3 for x in a)
seen={0}; stack=[0]
while stack:
    for x in a[stack.pop()]-seen:
        seen.add(x); stack.append(x)
assert len(seen)==count
# Every cycle spanning blocks projects to a simple base cycle, by the
# three-edge cut argument. Every crossing needs >=2 internal edges,
# so base cycles of length >=11 yield length >=33 automatically.
summary={}
for c in cycles(b,10):
    ell=len(c)
    lower=ell+sum(minima[choices[x]//3][frozenset((ports_for[x][c[i-1]],ports_for[x][c[(i+1)%ell]]))] for i,x in enumerate(c))
    assert lower>32, (c,lower)
    summary.setdefault(ell,[]).append(lower)
assert all(min(d.values())>=2 for d in minima)
for ell,vals in sorted(summary.items()):
    print('Base cycles:',ell,'count',len(vals),'minimum lifted length',min(vals))
print('VERIFIED: 370 vertices, 555 edges, connected, cubic, no cycles of length 4,8,16,32.')
assert Path(__file__).with_name('erdos64_370_edges.txt').read_text(encoding='ascii') == ('\n'.join(f'{x} {y}' for x,y in sorted(tuple(sorted(e)) for e in edges))+'\n')
