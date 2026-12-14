"""Reconstruct balanced six-port graphs from plantri -a sphere triangulations."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def audit(rotation):
    n = len(rotation)
    faces = []
    side = {}
    for u, neighbours in enumerate(rotation):
        for v in neighbours:
            if (u, v) in side:
                continue
            x, y = u, v
            face = []
            while (x, y) not in side:
                face.append(x)
                side[x, y] = len(faces)
                around = rotation[y]
                x, y = y, around[(around.index(x) + 1) % len(around)]
            assert (x, y) == (u, v) and len(set(face)) == len(face) == 3
            faces.append(face)
    edges = [(u, v) for u, v in side if u < v]
    assert len(edges) == 3*n - 6 and len(faces) == 2*n - 4
    degree = list(map(len, rotation))
    odd = sum(1 << v for v, d in enumerate(degree) if d % 2)
    masks = [(1 << u) | (1 << v) for u, v in edges]
    by_mask = {mask: i for i, mask in enumerate(masks)}
    dual = [[] for _ in faces]
    for i, (u, v) in enumerate(edges):
        a, b = side[u, v], side[v, u]
        dual[a].append((b, i))
        dual[b].append((a, i))
    results = Counter()
    # Only three edges come from two-neighbour rows. Their endpoint parity is forced.
    for i, j in combinations(range(len(edges)), 2):
        k = by_mask.get(odd ^ masks[i] ^ masks[j], -1)
        if k <= j:
            continue
        singles = {i, j, k}
        doubled_degree = degree.copy()
        for edge in singles:
            u, v = edges[edge]
            doubled_degree[u] += 1
            doubled_degree[v] += 1
        if any(d not in (4, 6) for d in doubled_degree) or doubled_degree.count(4) != 3:
            continue
        u, v = edges[i]
        black = {side[u, v]: False}
        queue = list(black)
        consistent = True
        for a in queue:
            for b, edge in dual[a]:
                colour = black[a] ^ (edge not in singles)
                if (edge in singles and colour) or (b in black and black[b] != colour):
                    consistent = False
                    break
                if b not in black:
                    black[b] = colour
                    queue.append(b)
            if not consistent:
                break
        if not consistent:
            continue
        assert len(black) == len(faces)
        rows = [face for a, face in enumerate(faces) if black[a]]
        rows.extend(edges[edge] for edge in sorted(singles))
        assert len(rows) == n
        graph = [[] for _ in range(2*n)]
        for row, columns in enumerate(rows, n):
            for col in columns:
                graph[row].append(col)
                graph[col].append(row)
        assert [2*len(adj) for adj in graph[:n]] == doubled_degree
        length = next((q for q in (4, 8, 16) if has_cycle(graph, q)), None)
        results[length or "avoids_4_8_16"] += 1
    return results


def has_cycle(graph, length):
    def extend(v, visited, depth):
        if depth == length:
            return start in graph[v]
        return any(w > start and w not in visited and extend(w, visited | {w}, depth+1)
                   for w in graph[v])
    for start in range(len(graph)):
        if extend(start, {start}, 1):
            return True
    return False


def parse(line):
    n, code = line.split()
    rotation = [[ord(c) - ord("a") for c in word] for word in code.split(",")]
    assert len(rotation) == int(n)
    return rotation


if __name__ == "__main__":
    assert audit(parse("4 bcd,adc,abd,acb")) == {"avoids_4_8_16": 4}
    for filename in sys.argv[1:]:
        totals = Counter()
        count = 0
        with Path(filename).open(encoding="ascii") as source:
            for line in source:
                if line.strip():
                    totals.update(audit(parse(line)))
                    count += 1
        print(f"{filename}: {count} triangulations, {dict(totals)}", flush=True)
