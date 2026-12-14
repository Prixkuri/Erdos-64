"""Exhaustive interval check on the base, independent of the expanded-edge BFS."""
from pathlib import Path
from search_f6 import short_cycles
from verify_f6 import BLOCKS, read_graph6

base_file = Path(__file__).with_name('k3_g15_n620.g6')
adj = read_graph6(base_file)
choices = list(map(int, base_file.with_suffix('.choices').read_text().strip()))
steps = {}
for choice in set(choices):
    n, edges, ports = BLOCKS[choice]
    local = [set() for _ in range(n)]
    for x,y in edges:
        local[x].add(y)
        local[y].add(x)
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            costs = set()
            stack = [(ports[i], {ports[i]})]
            while stack:
                v, used = stack.pop()
                if v == ports[j]:
                    costs.add(len(used))  # internal path plus one external edge
                    continue
                stack.extend((w,used|{w}) for w in local[v]-used)
            assert costs == set(range(min(costs), max(costs)+1))
            steps[choice,i,j] = min(costs),max(costs)

minimum_step = min(lo for lo,_ in steps.values())
checked = 0
least = float('inf')
witness = None
for cycle in short_cycles(adj, 64//minimum_step):
    bounds = [steps[choices[v],adj[v].index(cycle[i-1]),adj[v].index(cycle[(i+1)%len(cycle)])]
              for i,v in enumerate(cycle)]
    lo,hi = map(sum,zip(*bounds))
    assert lo > 64
    least = min(least,lo)
    checked += 1
    if witness is None and lo <= 128 <= hi:
        witness = (cycle,lo,hi)
assert (checked,least)==(100037,65) and witness
print('Checked',checked,'base cycles; shortest crossing cycle:',least)
print('128-cycle witness (base cycle and attainable interval):',witness)
