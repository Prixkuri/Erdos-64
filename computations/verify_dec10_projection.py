"""Fold the three adjacent commutation squares into a cubic graph with oriented 2-factor."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import sys

def template(k):
    d=k+1
    y,z,A,D=(list(range(i*d,(i+1)*d)) for i in range(4))
    n=4*d
    M=list(zip(range(n),range(n,2*n)))
    F=list(zip(y,y[1:]))+list(zip(z,z[1:]))+list(zip(A,D))
    F += [(n+i,n+j) for i,j in zip(y+z,A+D)]
    return 2*n,M,F

def solve(k, forbidden=(4,8,16)):
    n,m,f=template(k)
    stats=Counter()
    def fold(p,a,b):
        p=list(p)
        def root(i):
            while p[i]!=i:
                p[i]=p[p[i]]
                i=p[i]
            return i
        def merge(i,j):
            i,j=root(i),root(j)
            if i==j: return False
            p[max(i,j)]=min(i,j)
            return True
        merge(a,b)
        while True:
            changed=False
            for edges in (m+[(j,i) for i,j in m], f, [(j,i) for i,j in f]):
                D={}
                for i,j in edges:
                    x,y=root(i),root(j)
                    if x in D: changed |= merge(y,D[x])
                    else: D[x]=y
            if not changed: return tuple(root(i) for i in range(n))
    def cycle(g,k):
        def dfs(path):
            if len(path)==k: return path if path[0] in g[path[-1]] else None
            for w in sorted(g[path[-1]]):
                if w>path[0] and w not in path:
                    h=dfs(path+[w])
                    if h:return h
        for s in sorted(g):
            h=dfs([s])
            if h:return h
    @lru_cache(None)
    def visit(p):
        stats['states']+=1
        M={(p[a],p[b]) for a,b in m}|{(p[b],p[a]) for a,b in m}
        F={(p[a],p[b]) for a,b in f}
        if any(a==b for a,b in M|F) or M&F or any((b,a) in F for a,b in F):
            stats['invalid']+=1
            return
        g={a:set() for a in set(p)}
        for a,b in M|F: g[a].add(b);g[b].add(a)
        for d in forbidden:
            c=cycle(g,d)
            if c:
                stats[d]+=1
                for i,j in combinations(range(d),2):
                    if 3<=j-i<=d-3:
                        h=visit(fold(p,c[i],c[j]))
                        if h:return h
                return
        return p
    witness=visit(tuple(range(n)))
    print('k',k,'stats',stats,'witness',witness,flush=True)

def check_witness():
    paths=[[4,5,6,7,9,13],[11,15,27],[20,28],[21,8,12],[22,17,0,1,2,3]]
    pairs=[(0,9),(1,17),(2,7),(3,15),(4,20),(5,21),(6,22),(8,13),(11,27),(12,28)]
    m=dict(pairs+[(b,a) for a,b in pairs])
    t={a:b for path in paths for a,b in zip(path,path[1:])}
    b={m[mx]:m[t[mx]] for mx in t}
    bi={z:x for x,z in b.items()}
    u=lambda x:bi[t[b[x]]]
    assert [u(i) for i in range(4)]==[4,5,6,7]
    assert all(u(t[i])==t[u(i)] for i in range(3))
    vertices=list(m)
    assert len(vertices)==20==len(set(v for path in paths for v in path))
    g={v:set() for v in vertices}
    for a,z in pairs+list(t.items()):
        assert a!=z and z not in g[a]
        g[a].add(z);g[z].add(a)
    cycles=Counter()
    def walk(path):
        for w in g[path[-1]]:
            if w==path[0] and len(path)>2 and path[1]<path[-1]:
                cycles[len(path)]+=1
            if w>path[0] and w not in path:walk(path+[w])
    for a in vertices:walk([a])
    assert sorted(cycles.items())==[(3,2),(5,1),(6,3),(7,4),(9,1),(10,3),(11,2),(12,2),(13,2),(14,2),(15,1)]
    print('witness verified;',sorted(cycles.items()))

if __name__=='__main__':
    if len(sys.argv)==1:check_witness()
    else:solve(int(sys.argv[1]), tuple(map(int,sys.argv[2].split(","))) if len(sys.argv)>2 else (4,8,16))
