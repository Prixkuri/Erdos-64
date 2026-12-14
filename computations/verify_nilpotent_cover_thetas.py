"""Replay witnesses using edge lists only, with independent rank-two map checks."""

from itertools import combinations
from pathlib import Path
from math import isqrt
import json
import sys


def expected_edges(name):
    if name == 'k4':
        return set(combinations(range(4),2))
    if name == 'cube':
        return {(i,i^b) for i in range(8) for b in (1,2,4) if i<i^b}
    if name == 'prism':
        return ({e for e in combinations(range(3),2)}
                | {e for e in combinations(range(3,6),2)} | {(i,i+3) for i in range(3)})
    if name == 'ladder4':
        return {(i+j,i+j+1) for i in range(4) for j in (0,5)} | {(i,i+5) for i in range(5)}
    if name == 'wagner':
        return {tuple(sorted((i,(i+1)%8))) for i in range(8)} | {(i,i+4) for i in range(4)}
    assert name == 'alternating4'
    multiedges=[(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)]
    return {(v,i) for i,e in enumerate(multiedges,4) for v in e}


def verify(filename):
    name=Path(filename).name.removeprefix('nilpotent-').removesuffix('-thetas.json')
    data=json.loads(Path(filename).read_text(encoding='utf8'))
    edges=[tuple(e) for e in data['edges']]
    assert {tuple(sorted(e)) for e in edges} == expected_edges(name)
    assert len(edges)==len(expected_edges(name))
    n=max(map(max,edges))+1
    sets=[{i} for i in range(n)]
    for u,v in edges[:n-1]:
        a,b=next(s for s in sets if u in s),next(s for s in sets if v in s)
        assert a!=b
        sets.remove(a);sets.remove(b);sets.append(a|b)
    assert len(sets)==1
    r=len(edges)-n+1
    universal={}
    pair_moduli=set()
    assignments={}
    longest=0
    for rec in data['records']:
        p=rec['p']
        assert type(p) is int and (p==0 or (p>=3 and all(p%i for i in range(2,isqrt(p)+1))))
        labels=[(0,0)]*(n-1)
        if 'pair' in rec:
            i,j=rec['pair']
            assert 0<=i<j<r
            use=set(range(n-1))|{n-1+i,n-1+j}
            labels += [(1,0) if k==i else (0,1) if k==j else (0,0) for k in range(r)]
        else:
            use=set(range(len(edges)))
            vals=tuple(tuple(t) for t in rec['labels'])
            assert p and len(vals)==r and all(len(v)==2 and all(type(x) is int and 0<=x<p for x in v) for v in vals)
            assert next(v for v in vals if any(v))==(1,0)
            assert next(v for v in vals if v[1])==(0,1)
            family=assignments.setdefault(p,set())
            assert vals not in family
            family.add(vals)
            labels+=list(vals)

        forward={}
        for k in use:
            u,v=edges[k];x,y=labels[k]
            forward[u,v]=(x,y);forward[v,u]=(-x,-y)
        paths=rec['paths']
        assert len(paths)==3 and len({w[0] for w in paths})==1
        d=len(paths[0])-1
        assert d>=2 and d&(d-1)==0 and all(len(w)==d+1 for w in paths)
        longest=max(longest,d)
        visited=set();endpoints=set();xs=[];ys=[]
        for path in paths:
            x=y=0
            lifted=[(path[0],0,0)]
            for u,v in zip(path,path[1:]):
                a,b=forward[u,v];x+=a;y+=b
                if p:x%=p;y%=p
                lifted.append((v,x,y))
            assert len(set(lifted))==d+1
            endpoints.add(lifted[-1]);visited.update(lifted)
            xs += [v[1] for v in lifted];ys += [v[2] for v in lifted]
        assert len(endpoints)==1 and len(visited)==3*d-1
        if 'pair' in rec:
            if p:
                assert ((i,j),p) not in pair_moduli
                pair_moduli.add(((i,j),p))
            else:
                assert (i,j) not in universal
                universal[i,j]=max(max(xs)-min(xs),max(ys)-min(ys))

    assert len(universal)==r*(r-1)//2
    for (i,j),width in universal.items():
        for p in range(3,width+1,2):
            if any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            if ((i,j),p) not in pair_moduli:
                assert p in assignments
    for p,family in assignments.items():
        expected=(p**r-1)*(p**r-p)//((p*p-1)*(p*p-p))
        if name=='alternating4':
            # Exhaust all canonical maps of the three chords. Compare the two genuine digons.
            from itertools import product
            admissible=set()
            for vals in product(list(product(range(p),repeat=2)),repeat=r):
                if next((v for v in vals if any(v)),None)!=(1,0) or next((v for v in vals if v[1]),None)!=(0,1):
                    continue
                delta={}
                for (u,v),(x,y) in zip(edges,[(0,0)]*(n-1)+list(vals)):
                    delta[u,v]=(x,y);delta[v,u]=(-x,-y)
                def vanishes(walk):
                    steps=[delta[u,v] for u,v in zip(walk,walk[1:])]
                    return all(sum(t[k] for t in steps)%p==0 for k in (0,1))
                if vanishes((0,4,1,5,0))==vanishes((2,7,3,8,2)):
                    admissible.add(vals)
            assert family==admissible
        else:
            assert len(family)==expected
    print(f'{name}: {len(universal)} chord pairs, {len(data["records"])} checked triples, '
          f'full maps { {p:len(f) for p,f in assignments.items()} }, longest arm {longest}')


if __name__=='__main__':
    for filename in sys.argv[1:]:
        verify(filename)
