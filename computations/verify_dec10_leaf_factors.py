"""Two depth-two stars, two leaves per parent, arbitrary leaf 2-factor."""
from itertools import combinations, product
from collections import Counter


def pairs(S):
    if not S:
        yield ()
        return
    a = S[0]
    for b in S[1:]:
        for rest in pairs(tuple(x for x in S if x not in (a,b))):
            yield ((a,b),)+rest


def verify(L):
    # A component of the graph on leaf triangles is a star on at most four
    # triangles. Encode components by the positions used on the nontriangle.
    count = Counter()
    for C in product(range(2),repeat=L):
        if C[0] or C > min(C[i:]+C[:i] for i in range(L)):
            continue
        forced = {tuple(sorted((i,(i+4)%L))) for i in range(L) if C[i]==C[(i+4)%L]}
        used = [x for e in forced for x in e]
        if len(used)!=len(set(used)):
            continue
        def siblings_ok(a,b):
            return not any((b-a)%L==j or (a-b)%L==j for j in (2,6,14) if j<L)
        if not all(siblings_ok(*e) for e in forced):
            continue
        def triangle_ok(S):
            # In a triangle, detour between two rim mates costs five or six.
            return all(not any((b-a)%L==j or (a-b)%L==j for j in (2,3,10,11) if j<L)
                       for a,b in combinations(S,2))
        def pieces(U):
            if not U:
                yield ()
                return
            for n in (2,3,4,5,6):
                for W in combinations(U[1:],n-1):
                    V=(U[0],)+W
                    choices=[]
                    if n==2 and C[V[0]]==C[V[1]] and siblings_ok(*V):
                        choices.append(("sib",V))
                    if n==3 and triangle_ok(V):
                        choices.append(("tri",V))
                    if n==4:
                        for p in pairs(V):
                            (a,b),(c,d)=p
                            if C[a]==C[b] and C[c]==C[d] and C[a]!=C[c] and all(triangle_ok(z) for z in p):
                                for h in (0,1):choices.append(("edge",p,h))
                    if n==5:
                        for a in V:
                            if all(C[b]!=C[a] for b in V if b!=a):
                                for p in pairs(tuple(x for x in V if x!=a)):
                                    if all(triangle_ok(z) for z in p):choices.append(("star2",a,p))
                    if n==6 and len({C[x] for x in V})==1:
                        for p in pairs(V):
                            if all(triangle_ok(z) for z in p):choices.append(("star3",p))
                    if choices:
                        for later in pieces(tuple(x for x in U if x not in V)):
                            for ch in choices:yield (ch,)+later
        for parts in pieces(tuple(x for x in range(L) if x not in used)):
            A=[set() for _ in range(L+2)]
            def node():A.append(set());return len(A)-1
            def edge(a,b):A[a].add(b);A[b].add(a)
            def parent(a,b,h):
                z=node();edge(z,a);edge(z,b);edge(z,L+h)
            def tri():
                u,v,w=node(),node(),node()
                edge(u,v);edge(v,w);edge(w,u);return (u,v,w)
            for i in range(L):edge(i,(i+1)%L)
            for a,b in forced:parent(a,b,C[a])
            for ch in parts:
                if ch[0]=="sib":
                    a,b=ch[1];parent(a,b,C[a])
                elif ch[0]=="tri":
                    for a,b in zip(ch[1],tri()):parent(a,b,C[a])
                elif ch[0]=="edge":
                    z=[]
                    for a,b in ch[1]:
                        u,v,w=tri();parent(a,u,C[a]);parent(b,v,C[b]);z.append(w)
                    parent(*z,ch[2])
                else:
                    hub=tri()
                    if ch[0]=="star2":
                        a=ch[1];h=C[a];parent(a,hub[2],h);p=ch[2]
                    else:
                        p=ch[1];h=1-C[p[0][0]]
                    for q,(a,b) in zip(hub,p):
                        u,v,w=tri();parent(a,u,C[a]);parent(b,v,C[b]);parent(w,q,h)
            if min(len(A[L]),len(A[L+1]))<2:
                continue
            def closed(r,u,mask,k):
                if k==1:return r in A[u]
                return any(closed(r,v,mask|1<<v,k-1) for v in A[u] if v>r and not (mask>>v&1))
            for k in (4,8,16):
                if any(closed(r,r,1<<r,k) for r in range(len(A))):
                    count[k]+=1;break
            else:raise AssertionError((L,C,parts,A))
    return dict(count)


if __name__=="__main__":
    for L in (5,6,7,9,11):
        print(L,verify(L),flush=True)
