"""Enumerate six-port distance lower bounds; also list core path lengths."""
from collections import Counter
from itertools import combinations, product

PAIRS = list(combinations(range(6), 2))
CROSS = [(i, j) for i, j in PAIRS if i // 2 != j // 2]
GATES = [(2, 5, 7), (3, 4, 7), (3, 5, 6), (1, 7, 8)]


def distances(n, edges):
    d = [[0 if i == j else 100 for j in range(n)] for i in range(n)]
    for i, j, cost in edges:
        d[i][j] = d[j][i] = cost
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def survives(edges, siblings):
    if any(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(edges,2)):
        return False
    group_pairs = {(a//2,b//2) for a,b in edges}
    if len(group_pairs) == 3:
        return False
    known = [(a,b,1) for a,b in edges]
    known += [(2*i,2*i+1,t) for i,t in enumerate(siblings) if t < 6]
    upper = distances(6, known)
    bounds = [(a,b,siblings[a//2] if a//2==b//2 else
               1 if (a,b) in edges else 5) for a,b in PAIRS]
    if any(upper[a][b] < t for a,b,t in bounds):
        return False
    for i in range(6):
        a = i-i%2
        s = (a+(2 if i%2 else 5))%6
        triple = [i,(i+1)%6,(i+2)%6]
        for deleted, cut, ports in [
            ([],triple,[6+j for j in triple]),
            ([a,a+1],[s],[a,a+1,6+s]),
        ]:
            graph = list(bounds)
            for j in range(6):
                if j in deleted:
                    continue
                graph.append((j,j+6,1))
                if j not in cut:
                    graph.append((j+6,12,1))
                if j%2==0:
                    graph.append((j+6,j+7,1))
            d = distances(13, graph)
            ds = sorted(d[x][y] for x,y in combinations(ports,2))
            if any(all(x>=y for x,y in zip(ds,gate)) for gate in GATES):
                return False
    return True


def main():
    counts = Counter()
    for mask in range(1<<len(CROSS)):
        edges = [e for i,e in enumerate(CROSS) if mask & (1<<i)]
        for siblings in product((2,3,6),repeat=3):
            if survives(edges,siblings):
                counts[len(edges),tuple(sorted(siblings))] += 1
                print(edges,siblings)
    assert counts == {(0,(2,2,2)):1,(2,(2,6,6)):3,(4,(2,2,6)):3}
    graph = [[] for _ in range(13)]
    for a,b in ([(0,2),(1,2),(3,4),(3,5),(6,7),(8,9),(10,11)] +
                [(i,i+6) for i in range(6)] + [(i+6,12) for i in range(6)]):
        graph[a].append(b)
        graph[b].append(a)
    def paths(v,target,seen):
        if v==target:
            return {len(seen)-1}
        return set().union(*(paths(w,target,seen|{w}) for w in graph[v] if w not in seen))
    for i,j in combinations([0,1,4,5],2):
        assert paths(i,j,{i}) == ({2,3,4,5,6,7,9,10,11} if i//2==j//2 else set(range(4,13)))


if __name__ == '__main__':
    main()
