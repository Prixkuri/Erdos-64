"""Finite checks for ../docs/notes/eg64-dec10-local-squares.en.md. No dependencies."""
from collections import Counter


def partitions(prefix=()):
    if len(prefix) == 9:
        yield dict(zip("abcdefguv", prefix))
        return
    for k in range(max(prefix, default=-1) + 2):
        yield from partitions(prefix + (k,))


def arrows(words, labels):
    edges = {(labels[x], labels[y]) for word in words
             for x, y in zip(word, word[1:])}
    return edges


def valid(edges):
    return (len(dict(edges)) == len({y for x, y in edges}) == len(edges)
            and all((y, x) not in edges for x, y in edges))


def cycle_lengths(t, b, labels):
    adj = {}
    def link(x, y):
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    for v in set(labels.values()):
        link((v, 0), (v, 1))
    for i, edges in enumerate((t, b)):
        for x, y in edges:
            link((x, i), (y, i))
    lengths = set()
    def visit(path):
        for v in adj[path[-1]]:
            if v == path[0] and len(path) >= 3:
                lengths.add(len(path))
            if v > path[0] and v not in path:
                visit(path + [v])
    for v in adj:
        visit([v])
    return lengths


if __name__ == "__main__":
    counts = Counter()
    total = 0
    for lab in partitions():
        total += 1
        t = arrows(("abc", "gfed", "uv"), lab)
        b = arrows(("cau", "bev", "fd", "gb"), lab)
        if valid(t) and valid(b):
            counts[min(cycle_lengths(t, b, lab) & {4, 8, 16})] += 1
    assert total == 21147 and counts == {4: 2, 8: 1, 16: 1}
    lab = {s: s for s in "paq cdef" if s != " "}
    one = cycle_lengths(arrows(("pa", "qcd", "ef"), lab),
                        arrows(("pcf", "qd", "ae"), lab), lab)
    assert one == {5, 9}
    print("partitions", total, "legal reverse cases", dict(counts),
          "one-square cycle lengths", sorted(one))
