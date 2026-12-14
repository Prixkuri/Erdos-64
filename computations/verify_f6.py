"""Check a mixed expansion on the actual edges. Standard Python, no dependencies.

python verify_f6.py k3_g15_n620.g6 k3_g15_n620.choices
Choices: 0=bare vertex, 1=triangle, 2..4=H7, 5..7=H15.
In a nonsymmetric block the offset selects the sorted neighbor attached to u.
"""
from collections import deque
from pathlib import Path
import sys


def read_graph6(path):
    data = [c - 63 for c in Path(path).read_bytes().strip()]
    assert data[0] == 63 and data[1] < 63
    n = data[1]*4096 + data[2]*64 + data[3]
    bits = (value >> shift & 1 for value in data[4:] for shift in reversed(range(6)))
    adj = [[] for _ in range(n)]
    for y in range(n):
        for x in range(y):
            if next(bits):
                adj[x].append(y)
                adj[y].append(x)
    assert all(len(row) == 3 for row in adj)
    return adj

H7 = ((1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4))
H15 = H7 + tuple((x+7,y+7) for x,y in H7) + ((1,8),(2,14),(14,9))
BLOCKS = [(1, (), (0,0,0)), (3, ((0,1),(1,2),(2,0)), (0,1,2))]
for n, edges, ports in [(7,H7,(0,1,2)),(15,H15,(14,7,0))]:
    for i in range(3):
        ordered = list(ports[1:])
        ordered.insert(i, ports[0])
        BLOCKS.append((n,edges,tuple(ordered)))


def block_cycles(block):
    n, edges, _ = block
    a = [[] for _ in range(n)]
    for x,y in edges:
        a[x].append(y)
        a[y].append(x)
    result=set()
    for start in range(n):
        stack=[(start,{start})]
        while stack:
            v,used=stack.pop()
            for w in a[v]:
                if w==start and len(used)>=3:
                    result.add(len(used))
                if w>start and w not in used:
                    stack.append((w,used|{w}))
    return result


class Expansion:
    def __init__(self, base, choices):
        self.base = base
        self.choices = list(choices)
        self.adj = [set() for _ in range(15*len(base))]
        for i,row in enumerate(base):
            self.internal(i,True)
            for j in row:
                if i<j:
                    self.link(i,j,True)

    def edge(self,x,y,add):
        if add:
            assert x!=y and y not in self.adj[x]
            self.adj[x].add(y)
            self.adj[y].add(x)
        else:
            self.adj[x].remove(y)
            self.adj[y].remove(x)

    def internal(self,i,add):
        for x,y in BLOCKS[self.choices[i]][1]:
            self.edge(15*i+x,15*i+y,add)

    def port(self,i,j):
        return 15*i + BLOCKS[self.choices[i]][2][self.base[i].index(j)]

    def link(self,i,j,add):
        self.edge(self.port(i,j),self.port(j,i),add)

    def change(self,i,choice):
        for j in self.base[i]:
            self.link(i,j,False)
        self.internal(i,False)
        self.choices[i]=choice
        self.internal(i,True)
        for j in self.base[i]:
            self.link(i,j,True)

    def short_cross_cycle(self,i,j):
        # An alternate path of at most 63 edges is exactly what closes a cycle
        # of length at most 64 through this edge. Two radius-31 balls either
        # meet or have adjacent boundary vertices in this case.
        x,y=self.port(i,j),self.port(j,i)
        self.edge(x,y,False)
        try:
            left,right={x},{y}
            front,back={x},{y}
            for _ in range(31):
                front={v for u in front for v in self.adj[u]}-left
                left.update(front)
                back={v for u in back for v in self.adj[u]}-right
                right.update(back)
                if left & right:
                    return True
            return any(self.adj[u] & right for u in front)
        finally:
            self.edge(x,y,True)

    def verify(self):
        active={v for v,row in enumerate(self.adj) if row}
        n=sum(BLOCKS[c][0] for c in self.choices)
        assert len(active)==n and all(len(self.adj[v])==3 for v in active)
        seen={min(active)}
        queue=deque(seen)
        while queue:
            for v in self.adj[queue.popleft()]-seen:
                seen.add(v)
                queue.append(v)
        assert seen==active
        for c in set(self.choices):
            assert not block_cycles(BLOCKS[c]) & {4,8,16,32,64}
        for i,row in enumerate(self.base):
            for j in row:
                if i<j:
                    assert not self.short_cross_cycle(i,j), (i,j)
        print(f'Verified {n} vertices, {3*n//2} edges, connected, cubic; no 4,8,16,32,64-cycle.')


if __name__=='__main__':
    if not __debug__:
        sys.exit('Run without -O so verification assertions are enabled.')
    if len(sys.argv)==1:
        base_file=Path(__file__).with_name('k3_g15_n620.g6')
        choices_file=base_file.with_suffix('.choices')
    elif len(sys.argv)==3:
        base_file, choices_file=map(Path,sys.argv[1:])
    else:
        sys.exit('Usage: python verify_f6.py [BASE.g6 CERTIFICATE.choices]')
    base=read_graph6(base_file)
    choices=list(map(int,choices_file.read_text().strip()))
    assert len(choices)==len(base) and all(0<=c<8 for c in choices)
    Expansion(base,choices).verify()
