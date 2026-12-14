"""Enumerate the four-neighbor boundary tests over F_2. Run with python -B."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def transpose(rows, width):
    return tuple(sum((row >> i & 1) << j for j, row in enumerate(rows))
                 for i in range(width))


def subset_sums(rows):
    result = [0]
    for row in rows:
        result += [value ^ row for value in result]
    return result


def low(value):
    return value.bit_count() in (1, 2)


def core_types():
    def separated(rows):
        return all(low(a ^ b) for a, b in combinations(rows, 2))

    types = set()
    for rows in combinations(range(16), 4):
        cols = transpose(rows, 4)
        if separated(rows) and separated(cols):
            types.add(min(tuple(sorted(transpose(order, 4))) for order in permutations(cols)))
    return sorted(types)


@cache
def secondary_blocks(core, n):
    """Sort the columns of C. At most four are nonconstant (distance sum <= 12)."""
    pairs = [k for k in range(16) if k.bit_count() == 2]
    p = subset_sums(core)
    critical = [k for k in range(16) if k.bit_count() % 2 and not low(p[k])]
    assert critical  # A critical set forces at most two all-one columns.
    result = []
    for count in range(5):
        for cols in combinations_with_replacement(range(1, 15), count):
            rows = transpose(cols, 4)
            c = subset_sums(rows)
            if not all(low(c[k]) for k in pairs):
                continue
            for ones in range(min(2, n-count) + 1):
                if all(1 <= c[k].bit_count() + ones <= 2 for k in critical):
                    result.append(transpose((0,) * (n-count-ones) + cols + (15,) * ones, 4))
    return result


def targets(core, side, other, n):
    """For each selected T-subset return admissible XORs of its E rows."""
    p, c, d = map(subset_sums, (core, side, other))
    allowed = {}
    for t_mask in range(1 << n):
        k = t_mask.bit_count()
        if k > 3:
            continue
        values = set(range(1 << n))
        for y_mask in range(15):  # The omitted set of size four already loses two rows.
            if not (y_mask or t_mask):
                continue
            ell = y_mask.bit_count()
            fixed = ell - 2 * (ell >= 2) + low(p[y_mask] ^ d[t_mask])
            if fixed >= 2:
                continue
            values = {e for e in values if fixed + min(
                k + low(c[y_mask] ^ e),
                k - 2 * (k >= 2) + (c[y_mask] ^ e).bit_count()) >= 2}
        allowed[t_mask] = values
    return allowed


def has_completion(forward, backward, n):
    if any(not v for table in (forward, backward) for v in table.values()):
        return False
    masks = tuple(backward)
    prefixes = [tuple({v & ((1 << depth)-1) for v in backward[m]} for m in masks)
                for depth in range(n+1)]

    def extend(depth, row_sums, col_sums):
        if depth == n:
            return True
        bit = 1 << depth
        for row in forward[bit]:
            if any((v ^ row) not in forward[k+bit] for k, v in enumerate(row_sums)
                   if k+bit in forward):
                continue
            cols = [v | (((row & mask).bit_count() % 2) << depth)
                    for v, mask in zip(col_sums, masks)]
            if all(x in p for x, p in zip(cols, prefixes[depth+1])):
                if extend(depth+1, row_sums + [v ^ row for v in row_sums], cols):
                    return True
        return False

    return extend(0, [0], [0] * len(masks))


def exclude(p, n):
    pt = transpose(p, 4)
    for c in secondary_blocks(p, n):
        for dt in secondary_blocks(pt, n):
            d = transpose(dt, n)
            forward = targets(p, c, d, n)
            reverse = targets(pt, dt, transpose(c, n), n)
            assert not has_completion(forward, reverse, n), (p, n, c, d)


def test_witness(p, c, d, e):
    n = len(e)
    for _ in range(2):
        sums = subset_sums(e)
        assert all(sums[m] in allowed for m, allowed in targets(p, c, d, n).items())
        p, c, d, e = transpose(p, 4), transpose(d, 4), transpose(c, n), transpose(e, n)


if __name__ == '__main__':
    types = core_types()
    admitted = {
        (0,3,5,6): ((12,4,8,0),(0,0,3,9),(3,5,2,0)),
        (0,3,5,9): ((12,4,8,0),(0,0,3,5),(3,5,2,8)),
        (1,2,4,7): ((12,4,0,8),(0,0,3,9),(3,5,2,8)),
        (1,7,11,13): ((0,12,4,8),(0,0,3,5),(3,5,2,8)),
        (3,5,6,15): ((12,4,0,8),(0,0,3,5),(3,5,8,6)),
        (3,5,9,15): ((12,4,0,8),(0,0,3,5),(3,5,8,6)),
    }
    assert len(types) == 11 and set(admitted) <= set(types)
    for p in types:
        if p in admitted:
            test_witness(p, *admitted[p])
        elif len(set(subset_sums(p))) == 16:
            for n in (4,5,6):
                exclude(p, n)
        else:
            exclude(p, 4)
    test_witness((7,11,13,14), (8,16,32,64), (0,0,0,1,2,4,8),
                 (9,18,36,120,92,106,113))
    print('11 core types; 6 pass at n=4; full rank excluded for n=4,5,6; witness at n=7.')
