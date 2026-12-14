"""Check how far a clean width-two strip can extend from two unrestricted endpoints."""
from functools import lru_cache
from itertools import combinations
import argparse
from treewidth_three import Bag, normalize
from treewidth_marked_max import search


@lru_cache(65536)
def sums(a, b):
    result = 0
    while a:
        bit = a & -a
        result |= b << (bit.bit_length() - 1)
        a -= bit
    return result


def main(use_dominance):
    small, large = Bag(3), Bag(4)
    mask = (1 << 32) - 1
    banned = sum(1 << i for i in (4, 8, 16, 32))

    def join(left, right):
        ld, lp = left
        rd, rp = right
        for i, j in large.cycle_pairs:
            if lp[i] and rp[j] and sums(lp[i], rp[j]) & banned:
                return None
        p = [0] * len(large.shapes)
        for i, j, out in large.forest_pairs:
            if lp[i] and rp[j]:
                p[out] |= sums(lp[i], rp[j]) & mask
        return tuple(min(3, x+y) for x, y in zip(ld, rd)), tuple(p)

    regular = search(regular_only=True)
    stars = [large.star(x) for size in range(4) for x in combinations(range(3), size)]
    tiles = set()
    for clean in regular.labels[4]:
        for star in stars:
            tile = join(clean, star)
            if tile is not None:
                tiles.add(tile)
    # Both strip ends use the apex (index zero). The old boundary is either
    # 0,1,2 (new point immediately forgotten), or 0,1,3 (forget an old endpoint).
    print('tiles', len(tiles), flush=True)
    drop = []
    for i, shape in enumerate(large.shapes):
        if any(3 in (p[0], p[-1]) for p in shape):
            continue
        projected = normalize(tuple(tuple(v for v in p if v != 3) for p in shape))
        drop.append((i, small.index[projected]))
    tables = []
    for old in [(0, 1, 2), (0, 1, 3), (0, 3, 1)]:
        lift = [large.index[normalize(tuple(tuple(old[v] for v in p) for p in shape))]
                for shape in small.shapes]
        cycles = [(lift.index(i), j) for i, j in large.cycle_pairs if i in lift]
        projections = {i: j for i, j in drop}
        forests = [(lift.index(i), j, projections[t]) for i, j, t in large.forest_pairs
                   if i in lift and t in projections]
        row = []
        for deg, p in tiles:
            if 3 not in old and deg[3] < 3:
                continue
            row.append((deg, [(i, p[j]) for i, j in cycles if p[j]],
                        [(i, p[j], t) for i, j, t in forests if p[j]]))
        tables.append((old, row))

    @lru_cache(None)
    def successors(state):
        degrees, p = state
        next_states = set()
        for old, rows in tables:
            d = [0] * 4
            for i, v in enumerate(old):
                d[v] = degrees[i]
            for td, cycles, forests in rows:
                if d[3] + td[3] < 3:
                    continue
                if any(p[i] and sums(p[i], s) & banned for i, s in cycles):
                    continue
                q = [0] * len(small.shapes)
                for i, s, t in forests:
                    if p[i]:
                        q[t] |= sums(p[i], s) & mask
                next_states.add(((0, min(3, d[1]+td[1]), min(3, d[2]+td[2])), tuple(q)))
        return tuple(next_states)

    states = {((0, 3, 3), (1,) + (0,) * (len(small.shapes) - 1))}
    step = 0
    while states:
        step += 1
        next_states = {t for s in states for t in successors(s)}
        # Less restrictive states suffice to witness any possible continuation.
        kept = []
        for ds, ps in sorted(next_states, key=lambda s: sum(x.bit_count() for x in s[1])-sum(s[0])):
            if not use_dominance or not any(all(v >= w for v, w in zip(dt, ds)) and
                       all(x & ~y == 0 for x, y in zip(pt, ps)) for dt, pt in kept):
                kept.append((ds, ps))
        new = set(kept)
        print('layer', step, 'reached', len(next_states), 'minimal', len(new), flush=True)
        if new == states:
            raise RuntimeError('Nonempty stable state set')
        states = new
    assert step == 27


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-dominance', action='store_true')
    main(not parser.parse_args().no_dominance)
