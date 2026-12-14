"""Greedily lower the order, checking the edges affected by each replacement."""
from pathlib import Path
import random
import sys
from verify_f6 import Expansion, read_graph6

base = Path(sys.argv[1])
labels = [int(c)+5 for c in base.with_suffix('.orientation').read_text().strip()]
graph = Expansion(read_graph6(base), labels)
graph.verify()
vertices = list(range(len(labels)))
random.Random(64).shuffle(vertices)
for i in vertices:
    original = graph.choices[i]
    for option in range(5):
        graph.change(i,option)
        if not any(graph.short_cross_cycle(i,j) for j in graph.base[i]):
            break
    else:
        graph.change(i,original)
graph.verify()
base.with_suffix('.choices').write_text(''.join(map(str,graph.choices))+'\n', encoding='ascii')
