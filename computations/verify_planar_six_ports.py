"""Read plantri -a sphere triangulations and expand their facial edge covers."""

import argparse
from collections import Counter
from pathlib import Path


def facial_triangles(rotation):
    faces = set()
    for v, neighbours in enumerate(rotation):
        for i, u in enumerate(neighbours):
            faces.add(tuple(sorted((u, v, neighbours[i - 1]))))
    if len(faces) != 2 * len(rotation) - 4:
        raise ValueError("nontriangular rotation")
    return sorted(faces)


def has_cycle(adj, length):
    def extend(start, v, used, depth):
        if depth == length:
            return start in adj[v]
        return any(
            extend(start, w, used | (1 << w), depth + 1)
            for w in adj[v]
            if w > start and not (used >> w) & 1
        )

    return any(extend(start, start, 1 << start, 1) for start in range(len(adj)))


def inspect(rotation, stats):
    n = len(rotation)
    edges = [(v, w) for v, ns in enumerate(rotation) for w in ns if v < w]
    if len(edges) != 3 * n - 6 or max(map(len, rotation)) > 6:
        raise ValueError("wrong triangulation class")
    faces = facial_triangles(rotation)
    edge_index = {e: i for i, e in enumerate(edges)}
    face_masks = []
    for a, b, c in faces:
        face_masks.append(sum(1 << edge_index[e] for e in ((a, b), (a, c), (b, c))))
    options = [[j for j, mask in enumerate(face_masks) if (mask >> i) & 1]
               for i in range(len(edges))]
    if any(len(choices) != 2 for choices in options):
        raise ValueError("each edge needs two incident faces")
    rows = []
    stats["maps"] += 1

    def cover(free, singles):
        if not free:
            if singles != 3:
                return
            stats["covers"] += 1
            adj = [[] for _ in range(2 * n)]
            for i, row in enumerate(rows, n):
                for v in row:
                    adj[i].append(v)
                    adj[v].append(i)
            if sorted(map(len, adj[:n])) != [2] * 3 + [3] * (n - 3):
                return
            stats["balanced"] += 1
            if has_cycle(adj, 8):
                return
            stats["no8"] += 1
            if has_cycle(adj, 16):
                return
            stats["no8_16"] += 1
            print("SURVIVOR", list(rows), flush=True)
            return
        bit = free & -free
        i = bit.bit_length() - 1
        for j in options[i]:
            mask = face_masks[j]
            if free & mask == mask:
                rows.append(faces[j])
                cover(free ^ mask, singles)
                rows.pop()
        if singles < 3:
            rows.append(edges[i])
            cover(free ^ bit, singles + 1)
            rows.pop()

    cover((1 << len(edges)) - 1, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maps", nargs="+", type=Path)
    for path in parser.parse_args().maps:
        stats = Counter()
        with path.open(encoding="ascii") as stream:
            for line in stream:
                order, entries = line.split()
                rotation = [[ord(c) - ord("a") for c in row] for row in entries.split(",")]
                if len(rotation) != int(order):
                    raise ValueError("rotation size inconsistent with header")
                inspect(rotation, stats)
        print(path.name, {k: stats[k] for k in ("maps", "covers", "balanced", "no8", "no8_16")})


if __name__ == "__main__":
    main()
