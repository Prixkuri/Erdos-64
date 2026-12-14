"""Check the 400 two-periodic templates from the near-antipodal case."""

from collections import Counter, defaultdict
from itertools import combinations, product


def path_test(e, spans, phases):
    def neighbors(label):
        side, x = label
        other = 1 - side
        result = set()
        for j, h in enumerate(spans):
            if x % 2 == phases[2 * j + side]:
                result.add((other, x - h - e * side))
            y = x + h + e * other
            if y % 2 == phases[2 * j + other]:
                result.add((other, y))
        return result

    def paths(root, limit):
        for nxt in neighbors(root):
            path = [root, nxt]
            while len(path) - 1 <= limit:
                yield tuple(path)
                tail, = neighbors(path[-1]) - {path[-2]}
                if tail in path:
                    break
                path.append(tail)

    roots = list(product(range(2), repeat=2))
    if any(len(neighbors(root)) != 2 for root in roots):
        return 'degree'
    for root in roots:
        for path in paths(root, 3):
            if len(path) >= 3 and root in neighbors(path[-1]):
                return 'finite'

    for length in (8, 16):
        for root in roots:
            side, start = root
            for first in paths(root, length - 3):
                end_side, end = first[-1]
                first_len = len(first) - 1
                if end_side == side and 2 + first_len + abs(end - start) == length:
                    return length
                # Begin the second B path after the first A interval.
                for step in range(1, length - first_len - 5):
                    for sign in (-1, 1):
                        x = end + sign * step
                        for second in paths((end_side, x), length - first_len - step - 5):
                            last_side, last = second[-1]
                            if last_side != side or last == start or not set(first).isdisjoint(second):
                                continue
                            if 4 + first_len + step + len(second) - 1 + abs(last - start) != length:
                                continue
                            if (end_side != side or max(end, x) < min(start, last)
                                    or max(start, last) < min(end, x)):
                                return length
    return 'open'


def graph_test(e, spans, phases):
    radius = 96
    graph = defaultdict(set)

    def add(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for side in (0, 1):
        for x in range(-radius, radius + 1):
            a, b = ('A', side, x), ('B', side, x)
            add(a, b)
            if x < radius:
                add(a, ('A', side, x + 1))
            for j, h in enumerate(spans):
                y = x - h - e * side
                if x % 2 == phases[2 * j + side] and abs(y) <= radius:
                    add(b, ('B', 1 - side, y))

    roots = [('B', side, x) for side, x in product(range(2), repeat=2)]
    if any(len(graph[root]) != 3 for root in roots):
        return 'degree'

    def has_cycle(root, second, length, allowed):
        visited = {root, second}

        def search(v, steps, rungs):
            for w in graph[v]:
                count = rungs + (w[0] != v[0])
                if count > max(allowed):
                    continue
                if w == root and steps + 1 == length and count in allowed:
                    return True
                if w in visited or steps + 1 >= length:
                    continue
                visited.add(w)
                if search(w, steps + 1, count):
                    return True
                visited.remove(w)
            return False

        return search(second, 1, int(root[0] != second[0]))

    for root in roots:
        if any(has_cycle(root, v, 4, {0}) for v in graph[root] if v[0] == 'B'):
            return 'finite'
    for length in (8, 16):
        for root in roots:
            if has_cycle(('A', *root[1:]), root, length, {2, 4}):
                return length
    return 'open'


if __name__ == '__main__':
    totals = Counter()
    for e in (0, 1):
        by_parity = Counter()
        for spans in combinations(range(1 - e, 6), 2):
            for phases in product(range(2), repeat=4):
                exact = path_test(e, spans, phases)
                explicit = graph_test(e, spans, phases)
                assert exact == explicit, (e, spans, phases, exact, explicit)
                by_parity[exact] += 1
        totals.update(by_parity)
        print(f'n mod 2 = {e}: {dict(by_parity)}')
    assert totals == {'degree': 292, 'finite': 24, 8: 54, 16: 30}, totals
    print(f'{sum(totals.values())} templates verified: {dict(totals)}')
