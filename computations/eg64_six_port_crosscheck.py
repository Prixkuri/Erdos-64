"""Independent enumeration of five paths in a subcubic disk with six terminals."""
from collections import Counter


PAIRS = ((0, 2), (1, 3), (2, 4), (3, 5), (4, 0))


def alternate(first, second):
    a, b = sorted(first)
    c, d = second
    return len({a, b, c, d}) == 4 and (a < c < b) != (a < d < b)


def allowed(adj):
    # Only terminal paths of lengths one, two and six are forbidden.
    for root in range(6):
        def visit(u, seen, depth):
            if u < 6 and depth in {1, 2, 6}:
                return False
            if depth < 6:
                for v in adj[u]:
                    if v not in seen and not visit(v, seen | {v}, depth + 1):
                        return False
            return True
        if not visit(root, {root}, 0):
            return False
    return True


def enumerate_unions(paths, adj, counts):
    stage = len(paths)
    counts[stage] += 1
    if stage == len(PAIRS):
        return
    a, b = PAIRS[stage]

    def add(path):
        # Generate complete vertex strings. Unused labels are introduced in
        # first-appearance order. All old nonterminals can be reused.
        if len(path) >= 3:
            trial = path + (b,)
            if all(not alternate(PAIRS[stage], PAIRS[i]) or set(trial) & set(p)
                   for i, p in enumerate(paths)):
                largest = max(len(adj) - 1, max(trial))
                new = [set(s) for s in adj] + [set() for _ in range(largest + 1 - len(adj))]
                for u, v in zip(trial, trial[1:]):
                    new[u].add(v)
                    new[v].add(u)
                if all(len(s) <= (2 if u < 6 else 3) for u, s in enumerate(new)) and allowed(new):
                    enumerate_unions(paths + (trial,), new, counts)
        if len(path) < 5:
            for v in range(6, max(len(adj), max(path) + 1) + 1):
                if v not in path:
                    add(path + (v,))

    add((a,))


if __name__ == '__main__':
    counts = Counter()
    enumerate_unions((), [set() for _ in range(6)], counts)
    print([counts[i] for i in range(len(PAIRS) + 1)])
    assert [counts[i] for i in range(len(PAIRS) + 1)] == [1, 3, 24, 6, 2, 0]
