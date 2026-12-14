"""Verify the path spectra and the two finite turn checks for pentagon clusters."""

from functools import cache
from itertools import combinations, permutations, product


# Each set counts the chosen internal path and one matching edge.
STEPS = {
    'A': (2, 5), 'B': (3, 4), 'R': (3, 4, 6, 7),
    'M': (2, 5, 6), 'D': (3, 5, 6), 'E': (4, 5, 7),
    'K': (3, 4, 5, 6, 7),
}
PORTS = {'P': range(5), 'T': range(5), 'K': range(3)}
TARGETS = sum(1 << length for length in (4, 8, 16, 32, 64, 128, 256, 512))


def label(kind, i, j):
    if kind == 'K':
        return 'K'
    if kind == 'P':
        return 'A' if (i - j) % 5 in (1, 4) else 'B'
    if 0 in (i, j):
        return 'R'
    if {i, j} in ({1, 2}, {3, 4}):
        return 'M'
    if {i, j} in ({1, 3}, {2, 4}):
        return 'D'
    return 'E'


def check_spectra():
    parts = {
        'P': [(0, 1, 2, 3, 4, 0)],
        'T': [(5, 0, 6), (5, 1, 2, 6), (5, 3, 4, 6)],
        'K': [(6, 0, 3), (6, 1, 4), (6, 2, 5), (3, 4, 5, 3)],
    }
    for kind, paths in parts.items():
        neighbors = [set() for _ in range(7)]
        for path in paths:
            for i, j in zip(path, path[1:]):
                neighbors[i].add(j)
                neighbors[j].add(i)
        for start, finish in combinations(PORTS[kind], 2):
            stack = [(start, {start})]
            lengths = set()
            while stack:
                v, used = stack.pop()
                if v == finish:
                    lengths.add(len(used))
                else:
                    stack.extend((w, used | {w}) for w in neighbors[v] - used)
            assert lengths == set(STEPS[label(kind, start, finish)])


def add_turn(bits, turn):
    result = 0
    for length in STEPS[turn]:
        result |= bits << length
    return result


@cache
def possible(sorted_turns):
    if not sorted_turns:
        return 1
    return add_turn(possible(sorted_turns[:-1]), sorted_turns[-1])


def misses(turns):
    return not (possible(''.join(sorted(turns))) & TARGETS)


def check_single_returns():
    bad_lengths = []
    for k in range(2, 66):
        f = k - 1
        failed = False
        for b in range((f + 3) // 4 + 1):
            for r in range(f - b + 1):
                for m in range(f - b - r + 1):
                    seeds = b + r + m
                    if seeds < f // 4:
                        continue
                    a = f - seeds
                    # K contains R. For the closing turn the weight is at least -2.
                    if seeds >= 2 and a - 2*b + r + 2*m - 2 >= 12:
                        continue
                    turns = 'A'*a + 'B'*b + 'R'*r + 'M'*m
                    if any(misses(turns + c) for c in STEPS):
                        failed = True
        if failed:
            bad_lengths.append(k)
    return bad_lengths


def exits(kind, incoming, phase):
    if kind == 'T' and incoming == 0:
        return (1, 2)
    result = []
    for j in PORTS[kind]:
        if j == incoming:
            continue
        t = label(kind, incoming, j)
        if (kind == 'K' or (kind == 'T' and t in ('R', 'M'))
                or (kind == 'P' and t == ('B' if phase == 2 else 'A'))):
            result.append(j)
    assert len(result) == 2
    return tuple(result)


@cache
def local_choices(kind, phase):
    inner, near, terminal, same, closing = set(), set(), set(), set(), set()
    for i, j, c in permutations(PORTS[kind], 3):
        a, b, d = label(kind, i, j), label(kind, i, c), label(kind, j, c)
        closing.add(a)
        same.add((a, b, d))
        if j in exits(kind, i, phase):
            inner.add(a)
            near.add((a, b, d))
            if c in exits(kind, i, phase):
                terminal.add((a, b, d))
    return inner, near, terminal, same, closing


def interior_words(rows):
    for word in product(*(r[0] for r in rows)):
        yield ''.join(word)


def short_failures():
    for k in range(2, 7):
        for kinds in product(PORTS, repeat=k):
            for start_phase in range(4):
                phase = start_phase
                rows = []
                for kind in kinds:
                    rows.append(local_choices(kind, phase))
                    phase = (phase + 1) % 4 if kind == 'P' else 0
                far = rows[0]
                for x, y, z in rows[-1][2]:
                    # Both returns end at the far vertex. The extra cycle is a digon.
                    for a, b, c in far[3]:
                        if misses(z + c):
                            for fixed in interior_words(rows[1:-1]):
                                if misses(fixed + x + a) and misses(fixed + y + b):
                                    yield k, k, kinds, start_phase
                    # The shorter return ends at position j (the far vertex is zero).
                    for j in range(1, k - 1):
                        for forward, replace, close in rows[j][1]:
                            for suffix in interior_words(rows[j+1:-1]):
                                if not misses(suffix + y + close):
                                    continue
                                for prefix in interior_words(rows[1:j]):
                                    for a in far[4]:
                                        if (misses(prefix + forward + suffix + x + a)
                                                and misses(prefix + replace + z + a)):
                                            yield k, k-j, kinds, start_phase


if __name__ == '__main__':
    check_spectra()
    bad = check_single_returns()
    assert bad == [2, 3, 4, 5, 6]
    joint = list(short_failures())
    assert not joint
    print('Port spectra verified. Possible failed single return lengths:', bad)
    print('Failed short return pairs:', len(joint))
