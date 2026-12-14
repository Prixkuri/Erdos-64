"""Try all extensions of a specified longest terminal path by a new ear."""

from collections import Counter
import argparse


def marked_path_lengths(adj, start, end, a, b):
    """Count ordinary edges on paths, recording traversal of a marked extra edge."""
    todo = [(start, frozenset([start]), 0, False)]
    while todo:
        v, visited, length, marked = todo.pop()
        if v == end:
            yield length, marked
            continue
        for w in adj[v] - visited:
            todo.append((w, visited | {w}, length + 1, marked))
        if not marked and v in (a, b):
            w = b if v == a else a
            if w not in visited:
                todo.append((w, visited | {w}, length, True))


def audit_lengths(adj, a, b, spectrum, h):
    # Trace the entire terminal path, including both possible directions
    # of the marked edge. This does not factor it into two disjoint paths.
    offsets = {d for d, mark in marked_path_lengths(adj, 0, h, a, b) if mark}
    assert offsets
    old_paths = {d for d, mark in marked_path_lengths(adj, a, b, a, b) if not mark}
    return {
        k for k in range(1, h + 1)
        if (k != 1 or b not in adj[a]) and
        all(k + d in spectrum for d in offsets) and
        all((k + d).bit_count() != 1 for d in old_paths)
    }


def path_lengths(adj, start, end, used=0):
    if used >> start & 1:
        return
    if start == end:
        yield 0
        return
    used |= 1 << start
    for nb in adj[start]:
        if not used >> nb & 1:
            for length in path_lengths(adj, nb, end, used):
                yield 1 + length


def linkage_lengths(adj, start, end, a, b):
    """Total lengths of disjoint paths start--a and b--end."""
    def visit(v, used, length):
        if v == b or (v == end and v != a):
            return
        used |= 1 << v
        if v == a:
            for tail in path_lengths(adj, b, end, used):
                yield length + tail
            return
        for nb in adj[v]:
            if not used >> nb & 1:
                yield from visit(nb, used, length + 1)
    yield from visit(start, 0, 0)


def legal(adj, a, b, spectrum, h):
    lengths = set(range(1 if b not in adj[a] else 2, h + 1))
    for x, y in ((a, b), (b, a)):
        for offset in linkage_lengths(adj, 0, h, x, y):
            lengths.intersection_update(k - offset for k in spectrum)
            if not lengths:
                return lengths
    for offset in path_lengths(adj, a, b):
        lengths = {k for k in lengths if (k + offset) & (k + offset - 1)}
        if not lengths:
            break
    return lengths


def add_ear(adj, a, b, k):
    nxt = [row.copy() for row in adj] + [set() for _ in range(k - 1)]
    sequence = [a, *range(len(adj), len(nxt)), b]
    for v, w in zip(sequence, sequence[1:]):
        nxt[v].add(w)
        nxt[w].add(v)
    return nxt


def insert_path(adj, spectrum, length, check):
    """Enumerate the intersections of one specified path with the current graph."""
    h = max(spectrum)
    old = set(range(len(adj)))

    def extend(graph, last, used, left):
        for k in range(1, left + 1):
            ends = [h] if k == left else old - used - {h}
            for w in ends:
                if k == 1 and w in graph[last]:
                    nxt = graph
                else:
                    if any(v in (0, h) and len(graph[v]) >= 2 for v in (last, w)):
                        continue
                    if k not in check(graph, last, w):
                        continue
                    nxt = add_ear(graph, last, w, k)
                if k == left:
                    yield nxt
                else:
                    yield from extend(nxt, w, used | {w}, left - k)
    yield from extend(adj, 0, {0}, length)


def search(spectrum, depth, preset=(), audit=False):
    h = max(spectrum)
    initial = [{j for j in (i - 1, i + 1) if 0 <= j <= h} for i in range(h + 1)]
    stats = Counter()

    def check(adj, a, b):
        values = legal(adj, a, b, spectrum, h)
        if audit:
            assert values == audit_lengths(adj, a, b, spectrum, h)
        return values

    def branch(adj, left):
        stats[left] += 1
        if not left:
            return False
        available = [v for v in range(len(adj)) if v not in (0, h) or len(adj[v]) < 2]
        deficient = [v for v in available if len(adj[v]) < (2 if v in (0, h) else 3)]
        choices = None
        inside = set(range(len(adj))) - {0, h}
        unseen = inside.copy()
        components = []
        while unseen:
            pending = [unseen.pop()]
            component = set(pending)
            while pending:
                nbrs = adj[pending.pop()] & unseen
                component.update(nbrs)
                pending.extend(nbrs)
                unseen.difference_update(nbrs)
            components.append(component)
        if len(components) > 1:
            part = min(components, key=len)
            choices = [(v, w, k) for v in part for w in inside - part
                       for k in check(adj, v, w)]
            if not choices:
                return True
        for v in sorted(deficient, key=lambda i: abs(2 * i - h)):
            possible = []
            for w in available:
                if v == w:
                    continue
                possible.extend((v, w, k) for k in check(adj, v, w))
                if choices is not None and len(possible) >= len(choices):
                    break
            if not possible:
                return True
            if choices is None or len(possible) < len(choices):
                choices = possible
        if choices is None:
            return False
        for a, b, k in choices:
            nxt = add_ear(adj, a, b, k)
            if not branch(nxt, left - 1):
                return False
        return True
    def seed(adj, remaining):
        if not remaining:
            return branch(adj, depth)
        return all(seed(nxt, remaining[1:])
                   for nxt in insert_path(adj, spectrum, remaining[0], check))

    return seed(initial, preset), dict(stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", nargs="?", type=int, default=4)
    parser.add_argument("--audit", action="store_true",
                        help="independently verify every computed legal ear length")
    args = parser.parse_args()
    spectra = [(3,4,9,13), (3,4,13,15), (3,4,29,31), (4,5,7,10), (4,5,7,11)]
    for s in spectra:
        excluded, stats = search(s, args.depth, (3, 4) if max(s) == 31 else (), args.audit)
        print(s, excluded, stats, flush=True)
        if not excluded:
            raise SystemExit("An extension remains unresolved at this depth")
