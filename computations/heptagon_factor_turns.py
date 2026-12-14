"""Check two possible returns in a prescribed sequence of heptagon turns."""

from functools import cache
from itertools import combinations, permutations, product


@cache
def misses(a, b, c):
    length = a + b + c
    bits = 1 << (2 * length + b + 2 * c)
    for count, step in ((a, 5), (b, 3), (c, 1)):
        for _ in range(count):
            bits |= bits << step
    power = 4
    while power < bits.bit_length():
        if bits & (1 << power):
            return False
        power *= 2
    return True


def dist(x):
    return min(x % 7, -x % 7)


def misses_turns(turns):
    return misses(*(turns.count(i) for i in (1, 2, 3)))


def parallel_returns():
    equal, unequal = [], []
    for last in (1, 2, 3):
        def turn(index):
            return 1 + (last - 1 + index) % 3

        for k in range(2, 16):
            fixed = [turn(i) for i in range(2 - k, 1)]
            bad = [d for d in (1, 2, 3) if misses_turns(fixed + [d])]
            for a, b in product(bad, repeat=2):
                changes = {dist(a + b), dist(a - b)} - {0}
                for change in changes:
                    if misses_turns([change, dist(2 * last)]):
                        equal.append((last, k, a, b, change))
            if k == 2:
                bad_double = bad
                continue
            interior = [turn(i) for i in range(2 - k, -1)]
            for a, b in product(bad, bad_double):
                changes = {dist(turn(-1) + b), dist(turn(-1) - b)} - {0}
                for change in changes:
                    if misses_turns(interior + [a, change, dist(2 * last)]):
                        unequal.append((last, k, a, b, change))
    return equal, unequal


def multiplicity_counts():
    counts = []
    for size in (2, 3, 4):
        pairs = list(combinations(range(size), 2))
        count = 0
        for left in combinations(range(7), size):
            for right in permutations(range(7), size):
                if all(dist(left[i] - left[j]) + dist(right[i] - right[j]) == 4
                       for i, j in pairs):
                    if size == 3:
                        assert sorted(dist(left[i] - left[j]) for i, j in pairs) == [1, 2, 3]
                    count += 1
        counts.append(count)
    return counts


def obstruction(seq, cutoff):
    for phase in range(len(seq)):
        def turn(j):
            return seq[(phase + j) % len(seq)]

        earlier = []
        fixed = [0, 0, 0]
        for k in range(2, cutoff + 1):
            fixed[turn(2 - k) - 1] += 1
            if k < 3:
                continue
            ends = [e for e in (1, 2, 3) if misses(
                *(n + (e == j) for j, n in enumerate(fixed, 1)))]
            for h, near_ends in earlier:
                inside = [turn(w) for w in range(2 - k, 1 - h)]
                inside.append(dist(2 * turn(0)))
                for far, near in product(ends, near_ends):
                    near_turn = turn(1 - h)
                    possibilities = {dist(near_turn + near), dist(near_turn - near)} - {0}
                    for change in possibilities:
                        counts = [inside.count(j) + (far == j) + (change == j) for j in (1, 2, 3)]
                        if misses(*counts):
                            return phase, k, h, far, near, change
            if ends:
                earlier.append((k, ends))
    return None


if __name__ == '__main__':
    result = obstruction((1, 2, 3), 15)
    print('Incompatible short return pair:', result)
    assert result is None
    equal, unequal = parallel_returns()
    assert equal == [(2, 3, 3, 3, 1)]
    assert unequal == [(2, 3, 3, 2, 3), (2, 5, 1, 2, 3)]
    print('Equal and unequal parallel returns:', equal, unequal)
    counts = multiplicity_counts()
    assert counts == [294, 196, 0]
    print('Labelled parallel configurations avoiding good pairs:', counts)
