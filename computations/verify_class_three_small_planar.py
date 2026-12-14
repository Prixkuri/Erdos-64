"""All indices <= 196, with three different matching labels in the abelian quotient."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path
from verify_heisenberg_small_lattices import divisors, graph as schreier_graph


def certificate_edges(name):
    path = Path(__file__).with_name(name)
    return {tuple(sorted(edge)) for edge in json.loads(path.read_text(encoding="utf-8"))["edges"]}


def check_square_certificate():
    edges = set()
    for j in range(4):
        a,b,c,d = range(4*j,4*j+4)
        edges.update(((a,c),(b,c),(a,d),(b,d),tuple(sorted((b,4*((j+1)%4))))))
    assert edges == certificate_edges("abelian-four-square-ring.json")


def bridge_differences():
    w = "0120121010210201"
    q = w[10:]+w[:10]+"10"*8+(w[2:]+w[:2])[::-1]+"01"*8
    pattern = set()
    x = y = 0
    for j, color in enumerate(q):
        side = j % 2
        pattern.add((x, y, side))
        sign = 1 - 2*side
        x += sign * (color == "1")
        y += sign * (color == "2")
    assert len(q) == 64 and (x,y) == (0,0)
    assert len(pattern) == 41
    differences = {(x-u, y-v) for (x,y,i),(u,v,j) in combinations(pattern,2) if i==j}
    variants = []
    for o,a,b in permutations(((0,0),(1,0),(0,1))):
        variants.append({(x*(a[0]-o[0])+y*(b[0]-o[0]),
                          x*(a[1]-o[1])+y*(b[1]-o[1])) for x,y in differences})
    return variants


def planar_graph(d, e, r):
    n = d*e
    def index(x, y):
        q, y = divmod(y, e)
        return (x-r*q) % d * e + y
    neighbors = [[] for _ in range(2*n)]
    for x in range(d):
        for y in range(e):
            s = index(x,y)
            for t in (s,index(x+1,y),index(x,y+1)):
                neighbors[s].append(n+t)
                neighbors[n+t].append(s)
    return neighbors


def three_paths(graph, length, budget):
    if 3*length-1 > len(graph):
        return False
    paths = defaultdict(lambda: [[], [], []])
    def search(t, previous, depth, used, first):
        if depth == length:
            inner = used ^ (1 << t) ^ 1
            buckets = paths[t]
            for left in buckets[(first+1)%3]:
                if inner & left:
                    continue
                together = inner | left
                if any(not (together & right) for right in buckets[(first+2)%3]):
                    return True
            if len(buckets[first]) < budget:
                buckets[first].append(inner)
            return False
        for u in graph[t]:
            if u != previous and not (used & (1 << u)):
                if search(u, t, depth+1, used | (1 << u), first):
                    return True
        return False
    for first,t in enumerate(graph[0]):
        for w in graph[t]:
            if w != 0 and search(w,t,2,1|(1<<t)|(1<<w),first):
                return True
    return False


def square_ring(graph):
    # Each square supplies two length-two paths between opposite terminals.
    through = defaultdict(list)
    for left, second in combinations(range(len(graph)//2), 2):
        for right, other in combinations(sorted(set(graph[left]) & set(graph[second])), 2):
            square = frozenset((left, second, right, other))
            for x,y in ((left,second),(second,left),(right,other),(other,right)):
                through[x].append((y,square))

    def extend(start, out, used, count):
        if count == 4:
            return start in graph[out]
        for w in graph[out]:
            for antipode, sq in through[w]:
                if used.isdisjoint(sq) and extend(start,antipode,used|sq,count+1):
                    return True
        return False
    return any(extend(start, out, sq, 1) for start in list(through)
               for out,sq in through[start])


def main():
    variants = bridge_differences()
    outcomes = Counter()
    remaining = []
    for n in range(1,197):
        for d in range(1,n+1):
            if n%d:
                continue
            e = n//d
            for r in range(d):
                def relation(vector):
                    x,y = vector
                    return y%e == 0 and (x-r*(y//e))%d == 0
                if any(map(relation, ((1,0),(0,1),(1,-1)))):
                    continue
                if any(not any(map(relation, diffs)) for diffs in variants):
                    outcomes["handcuffs"] += 1
                    continue
                graph = planar_graph(d,e,r)
                for length in (2,4,8,16):
                    if three_paths(graph,length,24):
                        outcomes[length] += 1
                        break
                else:
                    outcomes["remaining"] += 1
                    remaining.append((n,d,e,r))
    print("all", outcomes)
    print("remaining", dict(sorted(Counter(n for n,d,e,r in remaining).items())))
    return remaining


def screen_class_two_quotients(remaining):
    results = Counter()
    open_rows = []
    exceptions = [certificate_edges(f"abelian-heis-n4-exception-{j}.json") for j in (1,2,3)]
    for n,d,e,r in remaining:
        for m in divisors(n):
            if m == 1:
                continue
            todo = set(product(range(m),repeat=2))
            while todo:
                u,v = min(todo)
                orbit = {((u-d*b)%m,(v+e*a-r*b)%m)
                         for a,b in product(range(m),repeat=2)}
                assert orbit <= todo
                todo -= orbit
                graph = schreier_graph(d,e,r,m,u,v)
                assert graph is not None
                for length in (2,4,8,16):
                    if three_paths(graph,length,24):
                        results[length] += 1
                        break
                else:
                    if square_ring(graph):
                        results["four squares"] += 1
                        continue
                    edges = {(a,b) for a, row in enumerate(graph) for b in row if a<b}
                    if edges in exceptions:
                        results["16-vertex certificate"] += 1
                        continue
                    results["open"] += 1
                    open_rows.append((n,d,e,r,m,u,v))
    print("two-step classes", results, flush=True)
    print("open rows", open_rows, flush=True)
    assert not open_rows


if __name__ == "__main__":
    check_square_certificate()
    screen_class_two_quotients(main())
