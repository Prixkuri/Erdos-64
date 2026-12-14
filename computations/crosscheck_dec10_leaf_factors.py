"""Build unlabelled groups first, then add the rim edges in all cyclic orders."""
from itertools import combinations_with_replacement
from collections import Counter


def check(L):
    # Shape sizes are rim slots. For an isolated triangle, permuting its
    # three slots lets us specify just the number on side 1.
    variants={2:2,3:4,4:4,5:2,6:2}
    kinds=[(a,b) for a,n in variants.items() for b in range(n)]
    counts=Counter()
    for n in range(1,L//2+1):
        for K in combinations_with_replacement(kinds,n):
            if sum(a for a,b in K)!=L:continue
            adj=[0]*(L+2); tops=L,L+1;start=0
            def vertex():adj.append(0);return len(adj)-1
            def add(a,b):adj[a]|=1<<b;adj[b]|=1<<a
            def mate(a,b,c):
                p=vertex()
                for v in (a,b,tops[c]):add(p,v)
            def triangle():
                a,b,c=vertex(),vertex(),vertex();add(a,b);add(b,c);add(c,a);return a,b,c
            for size,col in K:
                s=start;start+=size
                if size==2:mate(s,s+1,col)
                elif size==3:
                    for i,v in enumerate(triangle()):mate(s+i,v,int(i<col))
                elif size==4:
                    ends=[]
                    for i in range(2):
                        a,b,c=triangle();mate(s+2*i,a,(col&1)^i);mate(s+2*i+1,b,(col&1)^i);ends.append(c)
                    mate(*ends,col>>1)
                else:
                    x=triangle()
                    if size==5:mate(s+4,x[2],col)
                    for i in range(size-3):
                        a,b,c=triangle();mate(s+2*i,a,col^1);mate(s+2*i+1,b,col^1);mate(c,x[i],col)
            if min(adj[r].bit_count() for r in tops)<2:continue
            # A real addition can be rejected as soon as it closes a 4- or
            # 8-cycle, regardless of which order will finish the rim.
            def short(a,b,wanted):
                def path(v,seen,d):
                    if d==wanted:return v==b
                    if v==b:return False
                    if d==wanted-1:return bool(adj[v]>>b&1)
                    row=adj[v]&~seen
                    while row:
                        bit=row&-row;row^=bit
                        if path(bit.bit_length()-1,seen|bit,d+1):return True
                    return False
                return path(a,1<<a,0)
            def rim(last,left):
                if not left:
                    if short(last,0,3) or short(last,0,7):return
                    add(last,0)
                    # Check the entire final graph, including its original edges.
                    hit=False
                    for a,row in enumerate(adj):
                        for b in range(a):
                            if row>>b&1:
                                adj[a]^=1<<b;adj[b]^=1<<a
                                hit=any(short(a,b,k-1) for k in (4,8,16))
                                add(a,b)
                                if hit:break
                        if hit:break
                    assert hit,(K,adj)
                    adj[last]^=1;adj[0]^=1<<last
                    counts["completed"]+=1
                    return
                row=left
                while row:
                    bit=row&-row;row^=bit;b=bit.bit_length()-1
                    if short(last,b,3) or short(last,b,7):continue
                    add(last,b);rim(b,left^bit);adj[last]^=bit;adj[b]^=1<<last
            counts["groups"]+=1;rim(0,(1<<L)-2)
    return dict(counts)


if __name__=="__main__":
    import sys
    for L in map(int,sys.argv[1:] or (5,6,7,9,11)):print(L,check(L),flush=True)
