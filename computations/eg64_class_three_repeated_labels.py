"""Check the 64-step word and the finite central phases of repeated-label covers."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd


def product(left, right):
    result = defaultdict(int)
    for s, x in left.items():
        for t, y in right.items():
            if len(s) + len(t) <= 3:
                result[s + t] += x * y
    return {key: value for key, value in result.items() if value}


def inverse(poly):
    neg = {key: -value for key, value in poly.items() if key}
    term = {'': 1}
    result = defaultdict(int, term)
    for _ in range(3):
        term = product(term, neg)
        for key, value in term.items():
            result[key] += value
    return {key: value for key, value in result.items() if value}


def power(poly, exponent):
    if exponent < 0:
        return power(inverse(poly), -exponent)
    result = {'': 1}
    for _ in range(exponent):
        result = product(result, poly)
    return result


def conjugate(conjugator, poly):
    return product(product(conjugator, poly), inverse(conjugator))


def commutator(left, right):
    return product(product(inverse(left), inverse(right)), product(left, right))


def verify_word():
    a = {'': 1, 'X': 1}
    b = {'': 1, 'Y': 1}
    c = commutator(a, b)
    u = commutator(c, a)
    v = commutator(c, b)
    letters = [{'': 1}, a, b]
    short = '0120121010210201'
    long = short[10:] + short[:10] + '10' * 8 + (short[2:] + short[:2])[::-1] + '01' * 8
    positions = [{'': 1}]
    for index, symbol in enumerate(long):
        step = letters[int(symbol)]
        positions.append(product(positions[-1], inverse(step) if index % 2 else step))
    assert positions[64] == {'': 1} and positions[16] == power(u, -2)
    xs = [f.get('X', 0) for f in positions]
    assert max(xs) - min(xs) <= 14
    checks = defaultdict(set)
    for i, j in combinations(range(64), 2):
        if i % 2 != j % 2 or xs[i] != xs[j]:
            continue
        f = product(positions[i], inverse(positions[j]))
        y = f.get('Y', 0)
        if y == 0:
            if f in (power(u, -2), power(u, 2)):
                key = 'central'
            else:
                if f.get('XY', 0) < 0:
                    f = inverse(f)
                if f == product(product(c, power(u, 2)), inverse(v)):
                    key = 'c-first'
                else:
                    assert f == product(product(c, power(u, -11)), inverse(v))
                    key = 'c-second'
        else:
            assert abs(y) == 1
            if y < 0:
                f = inverse(f)
            r = f.get('XY', 0)
            if f.get('XXY', 0) == r * (r - 1) // 2:
                shifted_b = conjugate(power(a, r), b)
                diff = product(f, inverse(shifted_b))
                assert diff == power(v, diff.get('XYY', 0))
                key = 'conjugate-of-b'
            elif f == product(b, power(u, 2)):
                key = 'b-first'
            else:
                assert f == conjugate(power(a, 8), product(b, power(u, 2)))
                key = 'b-second'
        checks[key].add((i, j))
    assert checks['central'] == {(0, 16)} | {(i, 80-i) for i in range(17, 33)}
    assert checks['c-first'] == {(4, 14), (5, 13), (6, 12)}
    assert checks['c-second'] == {(34, 44), (35, 43), (36, 42)}
    assert checks['b-first'] == {(1, 15), (2, 14), (3, 13)}
    assert checks['b-second'] == {(31, 47), (32, 46), (33, 45)}
    assert len(checks['conjugate-of-b']) == 11
    assert sum(map(len, checks.values())) == 40
    return {key: len(pairs) for key, pairs in checks.items()}


def two_layer_lengths(m, f, next_f):
    order = m // gcd(m, f)
    next_order = m // gcd(m, next_f)
    lengths = {2 * order, 2 * next_order}
    for i in range(1, order):
        for j in range(1, next_order):
            if (i * f - j * next_f) % m == 0:
                for first in (i, order - i):
                    for second in (j, next_order - j):
                        lengths.add(2 + 2 * first + 2 * second)
    return lengths


def verify_small_phases():
    for m in range(2, 15):
        hits = Counter()
        for slope in range(m):
            for offset in range(m):
                phases = [(offset + k*slope - k*(k+1)//2) % m for k in range(2*m)]
                if 0 in phases:
                    continue
                lengths = set()
                for i, f in enumerate(phases):
                    lengths.update(two_layer_lengths(m, f, phases[(i+1) % len(phases)]))
                shortest = min(length for length in lengths if length >= 4 and not length & (length-1))
                assert shortest in (8, 16)
                hits[shortest] += 1
        print(m, hits[8], hits[16])


if __name__ == '__main__':
    print(verify_word())
    verify_small_phases()
