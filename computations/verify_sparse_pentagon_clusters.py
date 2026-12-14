"""Finite single-return check when every cycle uses at least 15 blocks per uncovered vertex."""

from verify_pentagon_clusters import STEPS, add_turn


def short_check():
    spectra = dict(STEPS, U=(1,))
    targets = sum(1 << i for i in (4, 8, 16, 32, 64, 128))
    cases = 0
    for k in range(15, 32):
        f = k - 1
        for close, last in spectra.items():
            for u in range(k // 15 + 1):
                if not 1 <= u + (close == 'U') <= k // 15:
                    continue
                for b in range((f + 3) // 4 + 1):
                    for r in range(f - u - b + 1):
                        for m in range(f - u - b - r + 1):
                            if b + r + m + u < f // 4:
                                continue
                            a = f - u - b - r - m
                            bits = 1 << u
                            for tag, count in [('A', a), ('B', b), ('R', r), ('M', m)]:
                                for _ in range(count):
                                    bits = add_turn(bits, tag)
                            assert any((bits << d) & targets for d in last)
                            cases += 1
    return cases


def double_return_example():
    p = [[(i-1) % 5, (i+1) % 5] for i in range(5)]
    adj = [v.copy() for v in p] + [[x+5 for x in v] for v in p] + [[]]
    for x, y in ((0, 5), (6, 10), (10, 2), (10, 3)):
        adj[x].append(y)
        adj[y].append(x)
    lengths = set()
    for start in range(len(adj)):
        stack = [(start, {start})]
        while stack:
            v, used = stack.pop()
            if len(used) >= 3 and start in adj[v]:
                lengths.add(len(used))
            stack.extend((w, used | {w}) for w in adj[v] if w > start and w not in used)
    assert lengths == {3, 5, 6, 7, 9, 10}
    return sorted(lengths)


if __name__ == '__main__':
    print('Short configurations containing an uncovered vertex:', short_check())
    print('Cycle lengths in the two-return example:', double_return_example())
