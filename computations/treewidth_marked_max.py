"""Maximum private order of a treewidth-three region with one private degree-two vertex."""
from functools import lru_cache
from itertools import combinations

from treewidth_three import Bag, normalize


def search(regular_only=False):
    bags = {n: Bag(n) for n in (3, 4)}
    small, large = bags.values()
    banned = sum(1 << k for k in (4, 8, 16, 32))
    mask = (1 << 32) - 1
    stars = [large.star(x) for n in range(4) for x in combinations(range(3), n)]
    lift = [large.index[s] for s in small.shapes]
    drop = []
    for i, shape in enumerate(large.shapes):
        if all(3 not in (p[0], p[-1]) for p in shape):
            out = normalize(tuple(tuple(v for v in p if v != 3) for p in shape))
            drop.append((i, small.index[out]))

    @lru_cache(maxsize=65536)
    def sums(x, y):
        result = 0
        while x:
            bit = x & -x
            result |= y << (bit.bit_length()-1)
            x -= bit
        return result

    def join(left, right):
        ld, lp = left
        rd, rp = right
        for i, j in large.cycle_pairs:
            if lp[i] and rp[j] and sums(lp[i], rp[j]) & banned:
                return None
        paths = [0]*len(large.shapes)
        for i, j, out in large.forest_pairs:
            if lp[i] and rp[j]:
                paths[out] |= sums(lp[i], rp[j]) & mask
        return tuple(min(3, a+b) for a,b in zip(ld,rd)), tuple(paths)

    def introduce(s):
        p = [0]*len(large.shapes)
        for i, j in enumerate(lift):
            p[j] = s[1][i]
        return s[0]+(0,), tuple(p)

    def forget(s, first):
        for rotated in large.variants(s):
            for star in stars:
                d = rotated[0][3] + star[0][3]
                if (first and d != 2) or (not first and d < 3):
                    continue
                out = join(rotated, star)
                if out is not None:
                    p = [0]*len(small.shapes)
                    for i,j in drop:
                        p[j] |= out[1][i]
                    yield out[0][:3], tuple(p)

    class Catalogue:
        def __init__(self):
            self.labels = {3: {}, 4: {}}
            self.states = []

        def add(self, b, s):
            if s in self.labels[b]:
                return self.labels[b][s]
            i = len(self.states)
            orbit = bags[b].variants(s)
            self.labels[b].update(dict.fromkeys(orbit, i))
            self.states.append((b, min(orbit)))
            return i

    regular = Catalogue()
    empty = ((0, 0, 0), (1,)+(0,)*(len(small.shapes)-1))
    regular.add(3, empty)
    rules = set()
    for i, (b, s) in enumerate(regular.states):
        if b == 3:
            rules.add((regular.add(4, introduce(s)), (i,), 0))
        else:
            for out in forget(s, False):
                rules.add((regular.add(3, out), (i,), 1))
            # Every new pair is handled when its later orbit is processed.
            for other, j in list(regular.labels[4].items()):
                if j <= i:
                    out = join(s, other)
                    if out is not None:
                        rules.add((regular.add(4, out), (i,j), 0))
    assert len(regular.states) == 48
    regular_max = [-1]*len(regular.states)
    regular_max[0] = 0
    for _ in range(len(regular.states)+1):
        old = regular_max.copy()
        for dest, sources, gain in rules:
            if all(old[j] >= 0 for j in sources):
                regular_max[dest] = max(regular_max[dest], sum(old[j] for j in sources)+gain)
        if old == regular_max:
            break
    else:
        raise ValueError('No regular size bound')
    assert min(regular_max) == 0 and max(regular_max) == 15
    if regular_only:
        regular.maximum_private = tuple(regular_max)
        return regular

    marked = Catalogue()
    seeds = {}
    transitions = []
    for i, (b, s) in enumerate(regular.states):
        if b == 4:
            for out in forget(s, True):
                j = marked.add(3, out)
                seeds[j] = max(seeds.get(j, 0), regular_max[i]+1)
    for i, (b, s) in enumerate(marked.states):
        dest = {}
        if b == 3:
            dest[marked.add(4, introduce(s))] = 0
        else:
            for out in forget(s, False):
                dest[marked.add(3, out)] = 1
            for other, k in regular.labels[4].items():
                out = join(s, other)
                if out is not None:
                    j = marked.add(4, out)
                    dest[j] = max(dest.get(j, 0), regular_max[k])
        transitions.append(dest)
    assert len(marked.states) == 4354
    return marked.states, seeds, transitions


def maximum(states, seeds, transitions):
    # Collapse strongly connected components. Any positive internal arc pumps.
    n = len(states)
    reverse = [[] for _ in range(n)]
    for v, row in enumerate(transitions):
        for w in row:
            reverse[w].append(v)
    done = set()
    order = []
    for start in range(n):
        if start in done:
            continue
        todo = [(start, False)]
        while todo:
            v, after = todo.pop()
            if after:
                order.append(v)
            elif v not in done:
                done.add(v)
                todo.append((v,True))
                todo.extend((w,False) for w in transitions[v] if w not in done)
    component = [-1]*n
    groups = []
    for start in reversed(order):
        if component[start] != -1:
            continue
        k = len(groups)
        component[start] = k
        members = [start]
        for v in members:
            for w in reverse[v]:
                if component[w] == -1:
                    component[w] = k
                    members.append(w)
        groups.append(members)
    best = [-1]*len(groups)
    for v, gain in seeds.items():
        k = component[v]
        best[k] = max(best[k], gain)
    pumping = []
    for k, members in enumerate(groups):
        assert best[k] >= 0
        for v in members:
            for w, gain in transitions[v].items():
                if component[w] == k and gain:
                    pumping.append((v,w,gain))
                    best[k] = float('inf')
        for v in members:
            for w, gain in transitions[v].items():
                j = component[w]
                if j != k:
                    assert j > k
                    best[j] = max(best[j], best[k]+gain)
    print('states', len(states), 'components', len(groups),
          'transitions', sum(map(len,transitions)), 'positive internal arcs', len(pumping))
    for b in (3,4):
        values = [best[component[i]] for i,(size,_) in enumerate(states) if size == b]
        print('boundary', b, 'states', len(values), 'maximum private order', max(values),
              'unbounded states', values.count(float('inf')))
    return [best[component[i]] for i in range(n)]


if __name__ == '__main__':
    maximum(*search())
