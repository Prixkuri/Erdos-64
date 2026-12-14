"""Cross-check cyclic orders, three-port bounds, and face extensions for all four matchings."""
import json
from itertools import product
from pathlib import Path
import subprocess


def closed_lengths(adj, start, end):
    def walk(at, used):
        if at == end:
            return len(used) in {4, 8, 16, 32}
        return any(walk(v, used | {v}) for v in adj[at] if v not in used)
    return walk(start, {start})


def plane_faces(rot, edge_count):
    seen = set()
    faces = []
    for u, row in enumerate(rot):
        for v in row:
            if (u, v) in seen:
                continue
            a, b = u, v
            face = set()
            while (a, b) not in seen:
                seen.add((a, b))
                face.add(a)
                neighbours = rot[b]
                a, b = b, neighbours[(neighbours.index(a) + 1) % len(neighbours)]
            faces.append(face)
    if len(rot) - edge_count + len(faces) == 2:
        return faces


def fillings(adj):
    hub = 6
    rotations = [v for v, row in enumerate(adj) if v != hub and len(row) == 3]
    missing = [v for v, row in enumerate(adj) for _ in range(3 - len(row))]
    edge_count = sum(map(len, adj)) // 2
    total = 0
    for bits in product((0, 1), repeat=len(rotations)):
        rot = [row[:] for row in adj]
        rot[hub] = list(range(6))
        for v, flip in zip(rotations, bits):
            if flip:
                rot[v].reverse()
        faces = plane_faces(rot, edge_count)
        if faces is None:
            continue
        options = [[i for i, face in enumerate(faces) if v in face] for v in missing]
        for choices in product(*options):
            corners = [[] for _ in faces]
            for v, face in zip(missing, choices):
                corners[face].append(v)
            # A face with new interior vertices needs three distinct attachments.
            # A face with only two attachments may contain a single new edge.
            for attachments in corners:
                if not attachments or len(set(attachments)) >= 3:
                    continue
                if len(attachments) != 2 or len(set(attachments)) != 2:
                    break
                a, b = attachments
                if b in adj[a] or closed_lengths(adj, a, b):
                    break
            else:
                total += 1
    return total


if __name__ == "__main__":
    script = Path(__file__).with_name("eg64_six_degree_patch_search.mjs")
    for pattern, expected in (("0", 2), ("02", 10), ("03", 29), ("024", 9)):
        run = subprocess.run(["node", str(script), pattern], capture_output=True,
                             text=True, check=True)
        patches = [json.loads(line[6:]) for line in run.stdout.splitlines() if line.startswith("patch ")]
        assert len(patches) == expected
        completions = [fillings(p) for p in patches]
        print(pattern, "patches", len(patches), "orders", list(map(len, patches)),
              "admissible face assignments", sum(completions))
        assert not any(completions)
