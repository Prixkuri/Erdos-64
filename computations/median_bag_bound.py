"""Bound an arbitrary width-three graph with exactly three degree-two vertices,
all others of degree at least three, and no 4-, 8-, 16- or 32-cycle.

Pick one bag containing each exception and take their median in the
decomposition tree. Each exceptional vertex outside the median stays in its
own branch. Combine any ordinary branches with the exceptional branches
before testing their compatibility on the four common vertices. If all three
exceptions are in the median, combine the ordinary branches together.

Run with standard Python 3, beside treewidth_marked_max.py and treewidth_three.py.
"""
from functools import lru_cache
from itertools import combinations

from treewidth_marked_max import maximum, search
from treewidth_three import Bag, trace


TARGETS = (4, 8, 16, 32)
CUTOFF = max(TARGETS)
KEEP = (1 << CUTOFF) - 1


@lru_cache(maxsize=65536)
def reflected(mask):
    """Lengths of a second path collection that complete a forbidden cycle."""
    result = 0
    for k in range(1, CUTOFF):
        if mask & (1 << k):
            for target in TARGETS:
                if k < target:
                    result |= 1 << (target - k)
    return result


@lru_cache(maxsize=65536)
def length_sums(a, b):
    result = 0
    while a:
        first = a & -a
        result |= b << (first.bit_length() - 1)
        a -= first
    return result & KEEP


class MedianBag:
    def __init__(self):
        states, seeds, transitions = search()
        weights = maximum(states, seeds, transitions)
        self.bag = Bag(4)
        self.orbits = {}
        self.labeled = {}
        for weight, (size, state) in zip(weights, states):
            if size == 4:
                self.orbits.setdefault(weight, []).append(state)
                self.labeled.setdefault(weight, []).extend(self.bag.variants(state))
        self.histograms = {}
        # At each shape, group states by their mask of permitted lengths.
        for weight, rows in self.labeled.items():
            index = [{} for _ in self.bag.shapes]
            for i, (_, spectra) in enumerate(rows):
                for col, path_mask in enumerate(spectra):
                    if path_mask:
                        entry = index[col]
                        entry[path_mask] = entry.get(path_mask, 0) | (1 << i)
            self.histograms[weight] = index
        self.final_edges = []
        pairs = list(combinations(range(4), 2))
        for size in range(len(pairs) + 1):
            for chosen in combinations(pairs, size):
                paths = [0] * len(self.bag.shapes)
                bad = False
                for k in range(size + 1):
                    for subset in combinations(chosen, k):
                        shape = trace(subset)
                        if shape == 'cycle':
                            bad |= k in TARGETS
                        elif shape is not None:
                            paths[self.bag.index[shape]] |= 1 << k
                if not bad:
                    degree = tuple(sum(v in e for e in chosen) for v in range(4))
                    self.final_edges.append((degree, tuple(paths)))

    @lru_cache(maxsize=32768)
    def blockers(self, paths):
        blocked = [0] * len(self.bag.shapes)
        for left, right in self.bag.cycle_pairs:
            blocked[right] |= reflected(paths[left])
        return tuple((i, mask) for i, mask in enumerate(blocked) if mask)

    @lru_cache(maxsize=65536)
    def compatible_rows(self, paths, weight):
        possible = (1 << len(self.labeled[weight])) - 1
        index = self.histograms[weight]
        for i, forbidden in self.blockers(paths):
            for mask, rows in index[i].items():
                if mask & forbidden:
                    possible &= ~rows
            if not possible:
                break
        return possible

    def combine(self, a, b):
        # Called only for two spectra that passed the forbidden-cycle check.
        result = [0] * len(self.bag.shapes)
        for i, j, dest in self.bag.forest_pairs:
            if a[i] and b[j]:
                result[dest] |= length_sums(a[i], b[j])
        return tuple(result)

    @lru_cache(None)
    def pair_possible(self, a, b):
        return any(self.compatible_rows(paths, b) for _, paths in self.orbits[a])

    @lru_cache(maxsize=1024)
    def closing_options(self, degrees, exceptions):
        options = []
        for edges, local in self.final_edges:
            ds = [a+b for a, b in zip(degrees, edges)]
            if min(ds) >= 2 and ds.count(2) == exceptions:
                options.append(local)
        return options

    def can_finish(self, degrees, paths, exceptions=0):
        forbidden = self.blockers(paths)
        return any(all(not (local[i] & mask) for i, mask in forbidden)
                   for local in self.closing_options(tuple(min(3, d) for d in degrees), exceptions))

    @lru_cache(maxsize=8192)
    def degree_rows(self, degrees, weight):
        result = 0
        for i, (other, _) in enumerate(self.labeled[weight]):
            ds = [a+b for a, b in zip(degrees, other)]
            if min(ds) >= 2 and ds.count(2) == 1:
                result |= 1 << i
        return result

    def pair_with_one_bag_exception(self, a, b):
        for degrees, paths in self.orbits[a]:
            partners = self.compatible_rows(paths, b)
            if not partners:
                continue
            blocked = self.blockers(paths)
            for edges, local in self.final_edges:
                if any(local[i] & mask for i, mask in blocked):
                    continue
                ds = tuple(min(3, x+y) for x, y in zip(degrees, edges))
                if not (partners & self.degree_rows(ds, b)):
                    continue
                joined = self.combine(paths, local)
                if partners & self.degree_rows(ds, b) & self.compatible_rows(joined, b):
                    return True
        return False

    def triple_possible(self, a, b, c):
        for da, pa in self.orbits[a]:
            options = self.compatible_rows(pa, b)
            while options:
                bit = options & -options
                options -= bit
                db, pb = self.labeled[b][bit.bit_length() - 1]
                pcandidates = self.compatible_rows(pa, c) & self.compatible_rows(pb, c)
                if not pcandidates:
                    continue
                pab = self.combine(pa, pb)
                pcandidates &= self.compatible_rows(pab, c)
                while pcandidates:
                    bit = pcandidates & -pcandidates
                    pcandidates -= bit
                    dc, pc = self.labeled[c][bit.bit_length() - 1]
                    degrees = tuple(x+y+z for x, y, z in zip(da, db, dc))
                    if self.can_finish(degrees, self.combine(pab, pc)):
                        return True
        return False


def main():
    test = MedianBag()
    weights = sorted(test.orbits, reverse=True)
    capacity = max(weights)
    pair_bound = max(total for total in range(2*capacity + 1)
                     if any(a >= total-a and total-a in test.orbits and
                            test.pair_possible(a, total-a) for a in weights))
    print('Largest compatible two-branch private order:', pair_bound, flush=True)
    regular = search(regular_only=True)
    ordinary = max(w for w, (b, (deg, paths)) in zip(regular.maximum_private, regular.states)
                   if b == 4 and test.can_finish(deg, paths, 3))
    print('Largest ordinary private order with three boundary exceptions:', ordinary, flush=True)
    single = max(w for w in weights if any(
        test.can_finish(deg, paths, 2) for deg, paths in test.orbits[w]))
    print('Largest single-branch private order with two boundary exceptions:', single, flush=True)
    two = None
    for total in range(pair_bound, 1, -1):
        if any(a >= total-a and total-a in test.orbits and
               test.pair_with_one_bag_exception(a, total-a) for a in weights):
            print('Largest two-branch private order with one boundary exception:', total, flush=True)
            two = total
            break
    for total in range(3*pair_bound//2, 2, -1):
        for a in weights:
            for b in weights:
                c = total-a-b
                if not a >= b >= c or c not in test.orbits or a+b > pair_bound:
                    continue
                if all(test.pair_possible(x, y) for x, y in ((a,b), (a,c), (b,c))):
                    if test.triple_possible(a, b, c):
                        print('Largest feasible three-branch private order:', total,
                              'from weights', (a, b, c))
                        assert (ordinary, single, two, total) == (11, 11, 11, 11)
                        return
    raise AssertionError('No feasible three-branch order found')


if __name__ == '__main__':
    main()
