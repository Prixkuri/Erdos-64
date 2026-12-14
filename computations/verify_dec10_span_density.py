"""Circular frequency of one chord span from three disjoint 8-point arcs."""
from fractions import Fraction
from itertools import product

def transitions():
    q=8
    graph={v:set() for v in range(3*q)}
    for s in (0,q,2*q):
        for x in range(s,s+q-1):graph[x].add(x+1);graph[x+1].add(x)
    edges=[]
    def check(x,y,visited,k):
        if x==y:return k in (3,7,15)
        if k==15:return False
        return any(check(w,y,visited|{w},k+1) for w in graph[x]-visited)
    def visit(word):
        i=len(word)
        if i==q:
            edges.append((word[:-1],word[1:],int(word[-1]!="0")))
            return
        visit(word+"0")
        for sym,s in [("+",q),("-",2*q)]:
            y=i+s
            if check(i,y,{i},0):continue
            graph[i].add(y);graph[y].add(i)
            visit(word+sym)
            graph[i].remove(y);graph[y].remove(i)
    visit("")
    return edges

def potential(edges, rate):
    # h(v)>=h(u)+den*weight-num iff all directed cycles have mean <= rate.
    vertices={u for u,_,_ in edges}|{v for _,v,_ in edges}
    h=dict.fromkeys(vertices,0)
    for _ in range(len(h)):
        change=False
        for u,v,w in edges:
            val=h[u]+rate.denominator*w-rate.numerator
            if val>h[v]:
                h[v]=val;change=True
        if not change:return h
    return None
if __name__=="__main__":
    edges=transitions()
    print(len(edges),len(set(u for u,v,w in edges)),flush=True)
    for denom in range(2,24):
        a=next((Fraction(num,denom) for num in range((denom+1)//2,denom) if potential(edges,Fraction(num,denom)) is not None),None)
        print(denom,a,flush=True)
        if a and a<=Fraction(3,4):break
