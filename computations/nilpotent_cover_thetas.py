"""Find checked three-path witnesses in rank-two quotients of graph covers."""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path
import json
import sys
from abelian_quotients import base_edges, voltages
from nilpotent_theta_search import theta


def ordered_edges(name):
    edges = base_edges(name)
    if name == 'ladder4':
        return edges[:4] + edges[8:] + edges[4:8]
    reached={0}
    tree=[]
    queue=deque([0])
    while queue:
        u=queue.popleft()
        for e in edges:
            if u not in e:
                continue
            v=e[0]+e[1]-u
            if v not in reached:
                tree.append(e)
                reached.add(v)
                queue.append(v)
    return tree+[e for e in edges if e not in tree]


def rank_two_maps(r,p):
    for i,j in combinations(range(r),2):
        for mid in product(range(p), repeat=j-i-1):
            for suffix in product(list(product(range(p),repeat=2)),repeat=r-j-1):
                yield [(0,0)]*i+[(1,0)]+[(v,0) for v in mid]+[(0,1)]+list(suffix)


def solve(name):
    edges=ordered_edges(name)
    n=max(map(max,edges))+1
    tree=edges[:n-1]
    chords=edges[n-1:]
    records=[]
    exceptions=set()
    for i,j in combinations(range(len(chords)),2):
        sub=tree+[chords[i],chords[j]]
        rows,z=voltages(sub)
        d,vs,word=theta(rows,z,(),True)
        width=max(max(v[k] for _,v in vs)-min(v[k] for _,v in vs) for k in range(2))
        records.append({'pair':[i,j],'p':0,'paths':word})
        print(name,(i,j),'universal',d,'width',width,flush=True)
        for p in (3,5,7,11,13,17,19,23,29,31):
            if p>width:
                break
            try:
                d,_,word=theta(rows,z,((p,0),(0,p)),True)
                records.append({'pair':[i,j],'p':p,'paths':word})
            except ValueError:
                exceptions.add(p)
        assert width<32
    rows,z=voltages(edges)
    for p in sorted(exceptions):
        cnt=Counter()
        for vals in rank_two_maps(len(z),p):
            if name == 'alternating4' and ((vals[0] == (0,0)) != (vals[1] == vals[2])):
                # Opposite doubled edges must agree on vanishing in the characteristic quotient.
                continue
            reduced=[[(w,tuple(sum(t*v[k] for t,v in zip(delta,vals))%p for k in (0,1)))
                      for w,delta in rr] for rr in rows]
            d,_,word=theta(reduced,(0,0),((p,0),(0,p)),True)
            records.append({'labels':vals,'p':p,'paths':word})
            cnt[d]+=1
        print(name,'full modulo',p,dict(cnt),flush=True)
    Path('nilpotent-'+name+'-thetas.json').write_text(json.dumps({'edges':edges,'records':records},separators=(',',':')),encoding='utf8')


if __name__=='__main__':
    for arg in sys.argv[1:]:
        solve(arg)
