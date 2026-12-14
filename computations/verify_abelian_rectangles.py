"""Check the L-shaped lifted cycles for every pair of cycles of tested sizes in K6."""
from itertools import combinations, permutations


def orient_intersection(cycle1, cycle2):
    def edges(c):
        return {tuple(sorted((x,c[(k+1)%len(c)]))) for k,x in enumerate(c)}
    common = edges(cycle1) & edges(cycle2)
    if common:
        s = next(v for v in cycle1 if sum(v in e for e in common)==1)
    else:
        s = min(set(cycle1)&set(cycle2))
    def orient(c):
        k = c.index(s)
        c = c[k:]+c[:k]
        if common and tuple(sorted(c[:2])) not in common:
            c = c[:1]+c[:0:-1]
        return c
    a,b = orient(cycle1),orient(cycle2)
    t = 0
    for k in range(1,min(len(a),len(b))):
        if a[k]!=b[k]: break
        t+=1
    return a,b,t


def verify(a,b):
    a,b,t = orient_intersection(a,b)
    start=a[0]
    walk=[start]
    for c,turn in ((a,4),(b,2),(a,-2),(b,2),(a,-2),(b,-4)):
        vertices = c[1:] if turn>0 else c[:0:-1]
        walk.extend((vertices+(start,))*abs(turn))
    edge_index={e:i for i,e in enumerate(sorted({tuple(sorted(e)) for e in zip(walk,walk[1:])}))}
    flow=[0]*len(edge_index)
    track=[(start,tuple(flow))]
    for u,v in zip(walk,walk[1:]):
        i=edge_index[tuple(sorted((u,v)))]
        flow[i]=(flow[i]+(1 if u<v else -1))%5
        x=v,tuple(flow)
        if len(track)>=2 and x==track[-2]:
            track.pop()
        else:
            track.append(x)
    assert track[0]==track[-1]
    while track[1]==track[-2]:
        track=track[1:-1]
    assert len(track)-1==2*(4*len(a)+4*len(b)-2*t)
    assert len(set(track[:-1]))==len(track)-1


if __name__=='__main__':
    cycles=[]
    for n in range(3,7):
        for vertices in combinations(range(6),n):
            for tail in permutations(vertices[1:]):
                if tail[0]<tail[-1]: cycles.append(vertices[:1]+tail)
    count=0
    for a,b in combinations(cycles,2):
        if 1<=abs(len(a)-len(b))<=2 and set(a)&set(b):
            verify(a,b)
            count+=1
    print('Verified',count,'overlapping cycle pairs in K6, modulus 5, rectangle extents 4 and 4.')
