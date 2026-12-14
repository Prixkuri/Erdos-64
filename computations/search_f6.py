"""Orient H15 blocks so every cross-block cycle has length at least 65."""
import random
import sys
from collections import deque
from pathlib import Path


from verify_f6 import read_graph6


def short_cycles(adj, limit):
    for start in range(len(adj)):
        distance = {start: 0}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w > start and w not in distance:
                    distance[w] = distance[v] + 1
                    queue.append(w)
        path = [start]
        used = {start}

        def visit(v):
            if len(path) >= 3 and start in adj[v] and path[1] < v:
                yield tuple(path)
            for w in adj[v]:
                if w > start and w not in used and len(path) + distance[w] <= limit:
                    used.add(w)
                    path.append(w)
                    yield from visit(w)
                    path.pop()
                    used.remove(w)
        yield from visit(start)


def find_orientation(adj):
    rng = random.Random(64)
    constraints = []
    incidence = [[] for _ in adj]
    for c in short_cycles(adj, 16):
        # Each off-cycle u contributes two extra edges over the baseline 4|C|.
        required = (64 - 4*len(c))//2 + 1
        terms = []
        for i, v in enumerate(c):
            index = next(k for k,w in enumerate(adj[v]) if w not in (c[i-1],c[(i+1)%len(c)]))
            terms.append((v,index))
            incidence[v].append((len(constraints),index))
        constraints.append((required,terms))
    print('cycle constraints:', len(constraints), flush=True)
    for attempt in range(30):
        labels = [rng.randrange(3) for _ in adj]
        slack = [sum(labels[v]==i for v,i in terms)-required for required,terms in constraints]
        bad = {k for k,s in enumerate(slack) if s<0}
        for step in range(30000):
            if not bad:
                return labels
            k = rng.choice(sorted(bad))
            options = [(v,i) for v,i in constraints[k][1] if labels[v]!=i]
            def cost(option):
                v,i = option
                return sum((labels[v]==j and slack[t]<=0) - (i==j and slack[t]<0)
                           for t,j in incidence[v])
            if rng.random() < 0.08:
                v,i = rng.choice(options)
            else:
                rng.shuffle(options)
                v,i = min(options,key=cost)
            for t,j in incidence[v]:
                slack[t] += int(i==j) - int(labels[v]==j)
                if slack[t]<0:
                    bad.add(t)
                else:
                    bad.discard(t)
            labels[v]=i
    raise RuntimeError('Search budget exhausted')


if __name__ == '__main__':
    base = Path(sys.argv[1])
    labels = find_orientation(read_graph6(base))
    base.with_suffix('.orientation').write_text(''.join(map(str,labels))+'\n', encoding='ascii')
