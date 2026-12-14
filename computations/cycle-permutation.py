"""Audit two-spoke obstructions and find a dyadic witness in a cycle permutation graph."""
import argparse
from math import gcd

def two_spokes(p):
    n=len(p)
    for i in range(n):
        for j in range(i+1,n):
            d=j-i
            e=(p[j]-p[i])%n
            for a in (d,n-d):
                for b in (e,n-e):
                    length=a+b+2
                    if length & (length-1)==0:
                        return i,j,a,b,length
    return None

def search(n,node_limit):
    # Position 0 maps to 0 after a rotation. Propagate only pairwise constraints;
    # a witness has avoided all two-spoke powers, not necessarily all cycles.
    allowed=[[] for _ in range(n)]
    mask=(1<<n)-1
    for d in range(n):
        offsets=[]
        for e in range(1,n):
            if all((x+y+2)&(x+y+1) for x in (d,n-d) for y in (e,n-e)):
                offsets.append(e)
        allowed[d]=[sum(1<<((v+e)%n) for e in offsets) for v in range(n)]
    nodes=0
    def go(dom,p):
        nonlocal nodes
        nodes+=1
        if nodes>node_limit: raise TimeoutError
        if not dom:return p
        i=min(dom,key=lambda r:dom[r].bit_count())
        choices=dom[i]
        while choices:
            bit=choices&-choices;choices-=bit
            v=bit.bit_length()-1
            new={j:s&allowed[(j-i)%n][v] for j,s in dom.items() if i!=j}
            if all(new.values()):
                p[i]=v
                result=go(new,p)
                if result:return result
        return None
    if n<3:raise ValueError("n>=3")
    try:
        p=go({i:allowed[i][0] for i in range(1,n)},[0]*n)
        if p is not None:assert sorted(p)==list(range(n)) and not two_spokes(p)
        return nodes,p
    except TimeoutError:return nodes,"unknown"

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("n",type=int)
    parser.add_argument("--affine",type=int)
    parser.add_argument("--limit",type=int,default=200000)
    args=parser.parse_args()
    if args.affine is not None:
        assert gcd(args.n,args.affine)==1
        print(two_spokes([i*args.affine%args.n for i in range(args.n)]))
    else:print(search(args.n,args.limit))
