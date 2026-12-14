"""Independent constraint check of the seven cycle records and ten bridge records.
Distances use Python sets. On a ring we assign the position with the fewest
remaining choices and propagate constraints across both arcs to all positions.
"""
from functools import lru_cache
from itertools import product

def prof(a,b):return frozenset(a),frozenset(b)
def union(p,q):return p[0]|q[0],p[1]|q[1]
def shift(p,l):return prof((x+l for x in p[0]),(x+l for x in p[1]))
def sub(p,q):return p[0]<=q[0] and p[1]<=q[1]
def minimal(ps):return {p for p in ps if all(q==p or not sub(q,p) for q in ps)}
F={1,3,7,15,31,63}
D={2,6,14,30,62}
@lru_cache(maxsize=None)
def clear(p,q,gap):
    return not any(x+y+gap in F for x in p[0] for y in q[0]) and not any(
        x+y+gap in D for x in p[1] for y in q[1])
sm={prof(a,b)for a,b in [([0],[0]),([1],[0,1]),([0,2],[1,2]),([1,3],[1,2,3]),([0,2,4],[2,3,4])]}
pure=sm|{prof([1,3,5],[]),prof([0,2,4,6],[])}
raw={prof(a,b) for a,b in [([1,2],[1,2]),([2,3,4],[2,3,4]),(range(3,9),[1,2]),([2,3,5],range(1,6)),([3,4,5],range(1,6)),([1,2,4,5,6],range(3,7)),(range(5,12),range(1,6))]}
bridge=raw|{prof(a,b)for a,b in [([2,3],[1,2,3]),([3,4,5],[0,3,4,5]),([0,4,5,6],[1,4,5,6]),([0,4,5,6],range(2,7))]}
bridge=minimal(bridge)
assert len(bridge)==10
# Bridge induction needs coverage, not equality of the computed lower records.
assert all(any(sub(p,r)for p in sm|bridge)for r in raw)
for a in bridge:
    a=shift(a,1)
    for b in {prof([0],[]),prof([],[0])}|{shift(v,1)for v in bridge|pure}:
        assert not clear(a,b,0) or any(sub(p,union(a,b))for p in sm|bridge)
Z=prof([],[])
ordinary=[('S',prof([0],[])),('T',prof([],[0])),('O',prof([2],[1,2])),('O',prof([2,4],[2,3,4])),('O',prof([2,4,6],[])),('E',prof([1],[1])),('E',prof([1,3],[2,3])),('E',prof([1,3,5],[3,4,5])),('E',prof([1,3,5,7],[]))]
alpha=ordinary+[('M',p)for p in sorted(minimal(raw|{shift(p,1)for p in bridge}),key=lambda p:(sorted(p[0]),sorted(p[1])))]
K=len(alpha)
xm=1<<K; mixedbits=((1<<K)-1)^511; allbits=(1<<K)-1
def typemask(types):return sum(1<<i for i,(t,_) in enumerate(alpha+[('X',Z)]) if t in types)
endbits=typemask('OT');evenbits=typemask('TOSX');oddbits=typemask('TE')
def cutlinear(w):
    for i in range(len(w)):
        for j in range(i+2,len(w),2):
            if w[i][0] not in ('O','T') or w[j][0] not in ('O','T'):continue
            if all(v[0] in ('T','E') if (a-i)%2 else v[0] in ('T','O','S','X') for a,v in enumerate(w[i:j+1],i)):
                return True
    return False
def linegood(w):
    return not cutlinear(w) and all(clear(p,q,j-i) for i,(_,p) in enumerate(w) for j,(_,q) in enumerate(w) if i<j)
def bounds():
    ws=[(s,) for s in alpha if s[0]=='M']
    one=ws
    counts=[]
    for _ in range(8):
        one=[w+(v,) for w in one for v in ordinary if linegood(w+(v,))]
        counts.append(len(one))
    assert counts==[10,10,6,3,3,2,2,0],counts
    for l in range(2,17):
        ws=[s for w in ws for v in alpha if linegood(s:=(w+(v,) if l%2==0 else (v,)+w))]
    assert not ws
    print("ordinary extension",counts,"centered length 16",len(ws),flush=True)
def bitset(p):
    # Only the membership tests for the explicit target records are needed.
    return sum(1<<v for v in p[0] if v<=11)|(sum(1<<v for v in p[1] if v<=11)<<12)
targets=list(map(bitset,sm|raw))
def bits(mask):
    while mask:
        one=mask&-mask;yield one.bit_length()-1;mask-=one

def ring(n,rooted,probe=None):
    # X fixed at position 0 if rooted, otherwise M is fixed there.
    alphabet=alpha+[('X',Z)]
    allowed={(i,j,s):sum(1<<t for t,(_,q) in enumerate(alphabet)
             if clear(alphabet[s][1],q,abs(i-j)) and clear(alphabet[s][1],q,n-abs(i-j)))
             for i in range(n) for j in range(n) if i!=j for s in range(K+1)}
    contribute=[[bitset(union(shift(p,i),shift(p,n-i))) if i else 0 for _,p in alphabet]for i in range(n)]
    badarcs=[]
    for i in range(n):
        for l in range(2,n,2):
            badarcs.append([((i+j)%n,endbits if j in (0,l) else (oddbits if j%2 else evenbits)) for j in range(l+1)])
    states=0
    targetlist=targets
    if probe=="plain":targetlist=[]
    if probe=="remove-new":targetlist=list(map(bitset, sm|{prof([1,2],[1,2]),prof([2,3,4],[2,3,4]),prof(range(3,9),[1,2]),prof([2,3,5],range(1,6))}))
    def solve(dom,remaining,rootmask):
        nonlocal states
        states+=1
        if any(all(not(domain_allowed & ~ty) for j,ty in arc for domain_allowed in (dom[j],)) for arc in badarcs):
            return False
        if not remaining:return True
        j=min(remaining,key=lambda v:(dom[v].bit_count(), min(v,n-v)))
        rem=remaining-{j}
        for s in bits(dom[j]):
            m=rootmask|contribute[j][s]
            if rooted and any(m&t==t for t in targetlist):continue
            new=dom.copy();new[j]=1<<s
            for i in rem:
                new[i]&=allowed[j,i,s]
                if not new[i]:break
            else:
                if solve(new,rem,m):return True
        return False
    for d in (range(1,n//2+1) if rooted else [0]):
        dom=[allbits]*n;dom[0]=xm if rooted else mixedbits;dom[d]=mixedbits
        if probe=="plain":dom=[511]*n;dom[0]=xm if rooted else 511
        exists=solve(dom,set(range(n)),0)
        if probe is not None and exists:
            print("positive control",probe,n,rooted,states);return
        if exists:raise AssertionError((n,d,rooted))
    if probe is not None:raise AssertionError(("missing positive control",probe,n,rooted))
    print("rooted" if rooted else "central", n,states,flush=True)
if __name__=="__main__":
    ring(3,True,"plain")
    ring(6,False,"plain")
    ring(3,True,"remove-new")
    bounds()
    for n in range(3,24):
        if n&(n-1):
            if n<16:ring(n,False)
            ring(n,True)
