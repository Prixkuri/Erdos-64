"""Finite-state search for graphs of treewidth at most 3 avoiding selected cycle lengths."""
import argparse
import json
from collections import deque
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, permutations


def normalize(paths):
    return tuple(sorted(min(p, p[::-1]) for p in paths))


def trace(edges):
    """Read the paths of a linear forest on bag vertices, allowing parallel edges for a cycle."""
    adj = {}
    for index, (v, w) in enumerate(edges):
        adj.setdefault(v, []).append((w, index))
        adj.setdefault(w, []).append((v, index))
    if any(len(row) > 2 for row in adj.values()):
        return None
    used = set()
    paths = []
    for v, row in adj.items():
        if len(row) != 1 or row[0][1] in used:
            continue
        path = [v]
        while True:
            step = next(((w, i) for w, i in adj[path[-1]] if i not in used), None)
            if step is None:
                break
            w, i = step
            used.add(i)
            path.append(w)
        paths.append(tuple(path))
    if len(used) == len(edges):
        return normalize(paths)
    if paths:
        return None
    # A collection of cycles is useful only when it consists of a single cycle.
    reached = {next(iter(adj))}
    queue = list(reached)
    for v in queue:
        for w, _ in adj[v]:
            if w not in reached:
                reached.add(w)
                queue.append(w)
    return 'cycle' if len(reached) == len(adj) else None


class Bag:
    def __init__(self, size):
        self.size = size
        labels = tuple(range(size))
        shapes = {()}
        for n in range(2, size+1):
            for p in permutations(labels, n):
                shapes.add(normalize((p,)))
        if size > 5:
            raise ValueError('This implementation supports bags of at most five vertices.')
        for n in range(4, size+1):
            for p in permutations(labels, n):
                for split in range(2, n-1):
                    shapes.add(normalize((p[:split], p[split:])))
        self.shapes = sorted(shapes)
        self.index = {s: i for i, s in enumerate(self.shapes)}
        edges = [[e for p in s for e in zip(p, p[1:])] for s in self.shapes]
        self.cycle_pairs = []
        self.forest_pairs = []
        for i, left in enumerate(edges):
            for j, right in enumerate(edges):
                both = trace(left+right)
                if both == 'cycle':
                    self.cycle_pairs.append((i, j))
                elif both is not None:
                    self.forest_pairs.append((i, j, self.index[both]))
        self.relabels = []
        for perm in permutations(labels):
            mapping = [self.index[normalize(tuple(tuple(perm[v] for v in p) for p in s))]
                       for s in self.shapes]
            self.relabels.append((perm, mapping))

    def variants(self, state):
        deg, paths = state
        return {(tuple(deg[i] for i in p), tuple(paths[i] for i in mapping))
                for p, mapping in self.relabels}

    def star(self, ends):
        edges = [(self.size-1, x) for x in ends]
        paths = [0]*len(self.shapes)
        for r in range(len(edges)+1):
            for part in combinations(edges, r):
                shape = trace(part)
                if shape is not None:
                    paths[self.index[shape]] |= 1 << r
        return tuple(sum(i in e for e in edges) for i in range(self.size)), tuple(paths)


def run(targets, limit, cubic, sizes=False, two_ports=False, witness=None, minimum=None):
    t = max(targets)
    banned = sum(1 << l for l in targets)
    mask = (1 << t)-1
    @lru_cache(maxsize=65536)
    def sums(a, b):
        result = 0
        while a:
            bit = a & -a
            result |= b << (bit.bit_length()-1)
            a -= bit
        return result

    def join(bag, left, right):
        da, pa = left
        db, pb = right
        degree = tuple(x+y for x, y in zip(da, db))
        if cubic and max(degree) > 3:
            return None
        for i, j in bag.cycle_pairs:
            if pa[i] and pb[j] and sums(pa[i], pb[j]) & banned:
                return None
        result = [0]*len(bag.shapes)
        for i, j, out in bag.forest_pairs:
            if pa[i] and pb[j]:
                result[out] |= sums(pa[i], pb[j]) & mask
        return tuple(min(3, x) for x in degree), tuple(result)

    small, large = Bag(3), Bag(4)
    lift = [(i, large.index[s]) for i, s in enumerate(small.shapes)]
    drop = []
    for i, shape in enumerate(large.shapes):
        if any(3 in (p[0], p[-1]) for p in shape):
            continue
        simpler = normalize(tuple(tuple(v for v in p if v != 3) for p in shape))
        drop.append((i, small.index[simpler]))
    stars = [large.star(s) for r in range(4) for s in combinations(range(3), r)]
    finish = []
    for r in range(4):
        for chosen in combinations(combinations(range(3), 2), r):
            lengths = [0]*len(small.shapes)
            for k in range(r+1):
                for subset in combinations(chosen, k):
                    shape = trace(subset)
                    if shape is not None and shape != 'cycle':
                        lengths[small.index[shape]] |= 1 << k
            finish.append((tuple(sum(i in e for e in chosen) for i in range(3)), tuple(lengths)))

    # All bag-edge additions occur on forgetting an end, except in the final bag.
    empty = ((0, 0, 0), (1,)+(0,)*(len(small.shapes)-1))
    todo = deque([(3, empty)])
    known = {3: {empty: 0}, 4: {}}
    representatives = [(3, empty)]
    rules = set()
    derivation = {(False, empty): (empty, ('empty',))} if witness else {}
    introduced = set()
    four_so_far = []

    def push(bag, state, sources=(), gained=0, build=None):
        if state is None:
            return
        if state not in known[bag.size]:
            orbit = bag.variants(state)
            entry = bag.size, min(orbit)
            known[bag.size].update(dict.fromkeys(orbit, len(representatives)))
            representatives.append(entry)
            todo.append(entry)
            if witness:
                derivation[False, entry[1]] = state, build
        if sizes or minimum is not None:
            rules.add((known[bag.size][state], sources, gained))

    steps = 0
    while todo:
        size, state = todo.popleft()
        steps += 1
        if steps > limit:
            print('UNDECIDED at representative limit', limit, 'pending', len(todo), flush=True)
            return
        if steps % 1000 == 0:
            print(steps, 'representatives examined, pending', len(todo), flush=True)
        deg, paths = state
        identifier = known[size][state]
        if size == 3:
            for local in finish:
                if all(a+b >= 3 for a, b in zip(deg, local[0])) and join(small, state, local):
                    print('ACCEPT at step', steps)
                    return
            p4 = [0]*len(large.shapes)
            for i, j in lift:
                p4[j] = paths[i]
            fresh = deg+(0,), tuple(p4)
            variants = large.variants(fresh)
            push(large, fresh, (identifier,), build=('introduce', (False, state)))
            for earlier in four_so_far:
                for other in variants:
                    push(large, join(large, earlier, other),
                         (known[4][earlier], identifier),
                         build=('join', (False, earlier), (False, other)))
            introduced.update(variants)
        else:
            four_so_far.append(state)
            for other in introduced:
                push(large, join(large, state, other), (identifier, known[4][other]),
                     build=('join', (False, state), (False, other)))
            # Permute the labels to offer each of the four vertices for forgetting.
            for rotated in large.variants(state):
                for star in stars:
                    if rotated[0][3]+star[0][3] < 3:
                        continue
                    joined = join(large, rotated, star)
                    if joined is None:
                        continue
                    new = [0]*len(small.shapes)
                    for i, j in drop:
                        new[j] |= joined[1][i]
                    push(small, (joined[0][:3], tuple(new)), (identifier,), 1,
                         build=('forget', (False, rotated), star[0][:3]))
    print('EMPTY:', steps, 'representatives; labeled states', len(known[3]), len(known[4]))
    if sizes:
        # Height-bounded derivations in this finite grammar. A proven fixed point is an upper bound.
        best = [-1]*len(representatives)
        best[0] = 0
        for _ in range(len(best)+1):
            update = best.copy()
            for dest, sources, gain in rules:
                if all(best[s] >= 0 for s in sources):
                    update[dest] = max(update[dest], sum(best[s] for s in sources)+gain)
            if update == best:
                assert min(best) >= 0
                for b in (3, 4):
                    candidates = [best[i] for i, (s, _) in enumerate(representatives) if s == b]
                    print(f'{b} boundary vertices: maximum private vertices {max(candidates)}')
                break
            best = update
        else:
            print('No finite size bound certified by the stated iteration.')
    if not two_ports:
        return

    # Root at a bag containing one deficient vertex. The other may lie anywhere.
    def materialize(ref):
        marked_flag, desired = ref
        b = len(desired[0])
        bag = small if b == 3 else large
        original, rule = derivation[marked_flag, min(bag.variants(desired))]
        if rule[0] == 'empty':
            n, edges = 3, []
        else:
            n, edges = materialize(rule[1])
            if rule[0] == 'introduce':
                edges = [(u+(u >= 3), v+(v >= 3)) for u, v in edges]
                n += 1
            elif rule[0] == 'join':
                m, second = materialize(rule[2])
                offset = n-4
                edges += [(u+offset if u >= 4 else u, v+offset if v >= 4 else v)
                          for u, v in second]
                n += m-4
            else:
                edges += [(i, 3) for i in range(3) if rule[2][i]]
        for p, m in bag.relabels:
            if (tuple(original[0][i] for i in p), tuple(original[1][i] for i in m)) == desired:
                relabel = [p.index(i) for i in range(b)] + list(range(b, n))
                return n, [(relabel[u], relabel[v]) for u, v in edges]
        raise AssertionError('No relabeling for a reached state')

    def can_finish(state, missing):
        deg, _ = state
        for local in finish:
            final = [a+b for a, b in zip(deg, local[0])]
            if min(final) >= 2 and final.count(2) == 2-missing and join(small, state, local):
                if witness:
                    n, edges = materialize((bool(missing), state))
                    edges += [(i, j) for i, j in combinations(range(3), 2)
                              if local[1][small.index[((i,j),)]] & 2]
                    from pathlib import Path
                    Path(witness).write_text(json.dumps({'order': n, 'edges': sorted(
                        tuple(sorted(e)) for e in edges)})+'\n', encoding='ascii')
                return True
        return False

    if minimum is not None:
        regular_cost = [float('inf')]*len(representatives)
        regular_cost[0] = 0
        while True:
            old = regular_cost.copy()
            for dest, sources, gain in rules:
                regular_cost[dest] = min(regular_cost[dest], sum(old[i] for i in sources)+gain)
            if old == regular_cost:
                break
        # Witness reconstruction uses the existing regular trees. Check all their costs.
        if witness:
            for i, (b, state) in enumerate(representatives):
                assert materialize((False, state))[0]-b == regular_cost[i]
    marked = {3: {}, 4: {}}
    pending = deque()
    priority = []
    def mark(bag, state, build, cost):
        if state is None or (minimum is not None and cost+3 > minimum):
            return
        previous = marked[bag.size].get(state)
        if previous is not None and (minimum is None or previous <= cost):
            return
        orbit = bag.variants(state)
        marked[bag.size].update(dict.fromkeys(orbit, cost))
        canonical = min(orbit)
        if minimum is None:
            pending.append((bag.size, canonical))
        else:
            heappush(priority, (cost, bag.size, canonical))
        if witness:
            derivation[True, canonical] = state, build

    def forget_marked(state, first, cost):
        # The first marked operation forgets a vertex of degree exactly two.
        for rotated in large.variants(state):
            for star in stars:
                degree = rotated[0][3]+star[0][3]
                if (degree != 2 if first else degree < 3):
                    continue
                joined = join(large, rotated, star)
                if joined is None:
                    continue
                p3 = [0]*len(small.shapes)
                for i, j in drop:
                    p3[j] |= joined[1][i]
                mark(small, (joined[0][:3], tuple(p3)),
                     ('forget', (not first, rotated), star[0][:3]), cost+1)

    for i, (b, state) in enumerate(representatives):
        cost = regular_cost[i] if minimum is not None else 0
        if b == 3:
            if (minimum is None or cost+3 <= minimum) and can_finish(state, 0):
                print('TWO PORTS ACCEPT in the final bag')
                return
        else:
            forget_marked(state, True, cost)
    steps = 0
    while pending or priority:
        if minimum is None:
            b, state = pending.popleft()
            cost = 0
        else:
            cost, b, state = heappop(priority)
            if marked[b][state] != cost:
                continue
        steps += 1
        if steps > limit:
            print('TWO PORTS UNDECIDED at limit', limit, 'pending', len(pending))
            return
        if b == 3:
            if can_finish(state, 1):
                print('TWO PORTS ACCEPT at marked step', steps,
                      'order '+str(cost+3) if minimum is not None else '')
                return
            p4 = [0]*len(large.shapes)
            for i, j in lift:
                p4[j] = state[1][i]
            mark(large, (state[0]+(0,), tuple(p4)), ('introduce', (True, state)), cost)
        else:
            forget_marked(state, False, cost)
            for regular in known[4]:
                join_cost = cost + (regular_cost[known[4][regular]] if minimum is not None else 0)
                if minimum is not None and join_cost+3 > minimum:
                    continue
                mark(large, join(large, state, regular),
                     ('join', (True, state), (False, regular)), join_cost)
    print('TWO PORTS EMPTY:', steps, 'marked representatives, labeled states',
          len(marked[3]), len(marked[4]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('powers', nargs='*', type=int, default=[4, 8, 16])
    parser.add_argument('--limit', type=int, default=5000)
    parser.add_argument('--cubic', action='store_true')
    parser.add_argument('--sizes', action='store_true', help='bound the number of private vertices')
    parser.add_argument('--two-ports', action='store_true', help='allow two arbitrary degree-two vertices')
    parser.add_argument('--min-two-ports', type=int, metavar='N',
                        help='search for two arbitrary degree-two vertices through order N in cost order')
    parser.add_argument('--witness', help='save the first accepted two-port graph as a JSON edge list')
    args = parser.parse_args()
    if any(x < 4 or x & (x-1) for x in args.powers):
        parser.error('cycle lengths must be powers of two, at least four')
    run(set(args.powers), args.limit, args.cubic, args.sizes,
        args.two_ports or args.min_two_ports is not None, args.witness, args.min_two_ports)


if __name__ == '__main__':
    main()
