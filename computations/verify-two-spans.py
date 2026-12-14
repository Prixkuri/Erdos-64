"""Verify the small orders remaining in the two-span cycle-permutation proof."""
from itertools import combinations, product

def dyadic(n, red_edges):
    graph = [[] for _ in range(2*n)]
    def join(x,y):
        graph[x].append(y)
        graph[y].append(x)
    for i in range(n):
        join(i,(i+1)%n)
        join(i,n+i)
    for a,b in red_edges: join(a+n,b+n)
    for length in (4,8,16):
        if length>2*n: continue
        for start in range(2*n):
            stack=[(start,)]
            while stack:
                path=stack.pop()
                if len(path)==length:
                    if start in graph[path[-1]]: return path
                else: stack.extend(path+(w,) for w in graph[path[-1]] if w>start and w not in path)
    return None

def check_small():
    checked=0
    for n in range(4,13,2):
        # The analytic reductions leave two odd, non-diametral spans.
        for d,e in combinations(range(1,n//2,2),2):
            for p,q in product(range(2),repeat=2):
                edges=[(x,(x+h)%n) for h,par in ((d,p),(e,q)) for x in range(par,n,2)]
                nbr=[set() for _ in range(n)]
                for a,b in edges: nbr[a].add(b); nbr[b].add(a)
                if any(len(row)!=2 for row in nbr): continue
                reached={0}; stack=[0]
                while stack:
                    for w in nbr[stack.pop()]-reached:
                        reached.add(w);stack.append(w)
                if len(reached)!=n: continue
                assert dyadic(n,edges)
                checked+=1
    return checked

if __name__=="__main__":
    print("small connected cases checked:",check_small())
    p=[0,2,9,1,11,3,13,5,15,7,17,10,12,8,14,6,16,4]
    edge_list=list(zip(p,p[1:]+p[:1]))
    print("cycle in the explicit order-36 graph:",dyadic(len(p),edge_list))
