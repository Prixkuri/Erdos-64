"""Independent base-cycle check. Run with BASE.g6 CHOICES."""
from collections import Counter
from pathlib import Path
import sys

from search_f6 import short_cycles
from verify_f6 import BLOCKS, read_graph6


def cost_sets(choice):
    size, edges, ports = BLOCKS[choice]
    neighbors = [[] for _ in range(size)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    result = {}
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            costs = set()
            stack = [(ports[i], {ports[i]})]
            while stack:
                vertex, visited = stack.pop()
                if vertex == ports[j]:
                    costs.add(len(visited))  # internal edges plus one external edge
                else:
                    stack.extend((w, visited | {w}) for w in neighbors[vertex] if w not in visited)
            result[i, j] = sorted(costs)
    return result


def check(base_file, choices_file):
    graph = read_graph6(base_file)
    choices = list(map(int, Path(choices_file).read_text().strip()))
    assert len(choices) == len(graph)
    ports = [{w: i for i, w in enumerate(row)} for row in graph]
    costs = {c: cost_sets(c) for c in set(choices)}
    minimum_step = min(min(q) for row in costs.values() for q in row.values())
    limit = 64 // minimum_step
    count = Counter()
    least = None
    witness = None
    for cycle in short_cycles(graph, limit):
        count[len(cycle)] += 1
        turns = [costs[choices[v]][ports[v][cycle[i-1]],ports[v][cycle[(i+1) % len(cycle)]]]
                 for i, v in enumerate(cycle)]
        shortest = sum(row[0] for row in turns)
        assert shortest > 64, cycle
        least = shortest if least is None else min(least, shortest)
        if witness is None and shortest <= 128 <= sum(row[-1] for row in turns):
            attainable = {0}
            for row in turns:
                attainable = {a+b for a in attainable for b in row if a+b <=128}
            if 128 in attainable:
                witness = cycle
    assert least is not None and least <= (limit+1)*minimum_step and witness
    print('Base orders and counts:', dict(sorted(count.items())))
    print('Total base cycles checked:', sum(count.values()), 'true minimum crossing length:', least)
    print('128-cycle attainable on:', witness)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=3:
        sys.exit('Usage: python crosscheck_splice_f6.py BASE.g6 CHOICES (without -O)')
    check(*sys.argv[1:])
