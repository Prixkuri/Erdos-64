"""Find three length-16 cycles with zero binary sum in each of the six one-port caps."""
from itertools import combinations

from verify_only16 import building_blocks


def cycles_by_edges(graph, length):
    indices = {(u,v): i for i,(u,v) in enumerate((u,v) for u,row in enumerate(graph) for v in sorted(row) if u<v)}
    result = {}
    for start in range(len(graph)):
        def walk(path, mask):
            old = path[-1]
            if len(path)==length:
                if start in graph[old] and path[1]<old:
                    result[mask | 1<<indices[start,old]]=path
                return
            for new in sorted(graph[old]):
                if new>start and new not in path:
                    edge=(min(old,new), max(old,new))
                    walk(path+(new,), mask | 1<<indices[edge])
        walk((start,),0)
    return result


if __name__=='__main__':
    for n,graph in building_blocks()[0].items():
        cycles=cycles_by_edges(graph,16)
        first,second=next((a,b) for a,b in combinations(cycles,2) if a^b in cycles)
        third=first^second
        assert len({first,second,third})==3
        print(n,'vertices;',len(cycles),'cycles of length 16; three with binary sum zero:')
        for mask in (first,second,third):
            print(*cycles[mask])
