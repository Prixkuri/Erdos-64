"""Bound three marked regions meeting in a four-vertex bag, by cross-region cycles."""
from functools import lru_cache
from itertools import combinations
from treewidth_marked_max import search
from treewidth_three import Bag, trace


POWERS = (4,8,16,32)
BANNED = sum(1<<k for k in POWERS)
MASK = (1<<32)-1


@lru_cache(maxsize=65536)
def sums(a,b):
    result = 0
    while a:
        bit = a & -a
        result |= b << (bit.bit_length()-1)
        a -= bit
    return result


def merge(bag,left,right,known_safe=False):
    p,q = left[1],right[1]
    if not known_safe:
        for i,j in bag.cycle_pairs:
            if p[i] and q[j] and sums(p[i],q[j]) & BANNED:
                return None
    out = [0]*len(bag.shapes)
    for i,j,k in bag.forest_pairs:
        if p[i] and q[j]:
            out[k] |= sums(p[i],q[j]) & MASK
    return tuple(min(3,a+b) for a,b in zip(left[0],right[0])),tuple(out)


def final_edges(bag):
    result = []
    all_edges = list(combinations(range(4),2))
    for m in range(1<<6):
        chosen = [e for i,e in enumerate(all_edges) if m>>i & 1]
        p = [0]*len(bag.shapes)
        for k in range(len(chosen)+1):
            bad = False
            for es in combinations(chosen,k):
                shape = trace(es)
                if shape == 'cycle' and k in POWERS:
                    bad = True
                    break
                if shape not in ('cycle',None):
                    p[bag.index[shape]] |= 1<<k
            if bad:
                break
        else:
            result.append((tuple(sum(v in e for e in chosen) for v in range(4)),tuple(p)))
    return result


def inventory():
    states, seeds, arcs = search()
    capacity = [seeds.get(i, -1) for i in range(len(states))]
    for _ in range(len(states)+1):
        old = capacity.copy()
        for i, destinations in enumerate(arcs):
            if old[i] >= 0:
                for j, gain in destinations.items():
                    capacity[j] = max(capacity[j], old[i]+gain)
        if capacity == old:
            break
    else:
        raise ValueError('Unbounded region')
    assert min(capacity) >= 1
    return sorted(((capacity[i],state) for i,(b,state) in enumerate(states) if b == 4),
                  reverse=True)


class PairCompatibility:
    """Candidates are ordered by capacity, so their lowest set bit is a best partner."""
    def __init__(self, bag, candidates):
        self.rows = []
        for capacity, state in candidates:
            self.rows.extend((capacity,other) for other in sorted(bag.variants(state)))
        n = len(self.rows)
        self.full = (1<<n)-1
        self.partner = [[0]*32 for _ in bag.shapes]
        for j in set(j for _,j in bag.cycle_pairs):
            packed = [bytearray((n+7)//8) for _ in range(32)]
            for k,(_,state) in enumerate(self.rows):
                bits = state[1][j]
                while bits:
                    bit = bits & -bits
                    packed[bit.bit_length()-1][k//8] |= 1 << (k%8)
                    bits -= bit
            self.partner[j] = [int.from_bytes(x,'little') for x in packed]
        self.opposites = [[j for i,j in bag.cycle_pairs if i==sh] for sh in range(len(bag.shapes))]

    @lru_cache(maxsize=65536)
    def bad(self, shape, lengths):
        forbidden = 0
        while lengths:
            bit = lengths & -lengths
            n = bit.bit_length()-1
            for power in (4,8,16,32):
                if 0 <= power-n < 32:
                    forbidden |= 1 << (power-n)
            lengths -= bit
        answer = 0
        for j in self.opposites[shape]:
            bits = forbidden
            while bits:
                bit = bits & -bits
                answer |= self.partner[j][bit.bit_length()-1]
                bits -= bit
        return answer

    @lru_cache(maxsize=4096)
    def allowed(self, paths):
        rejected = 0
        for i, x in enumerate(paths):
            if x:
                rejected |= self.bad(i,x)
        return self.full ^ rejected


def closed_bound(threshold):
    bag = Bag(4)
    candidates = inventory()
    compat = PairCompatibility(bag,candidates)
    local = final_edges(bag)
    print('Four-bag marked representatives',len(candidates),'labeled states',len(compat.rows))
    one = 0
    for cap, state in candidates:
        if cap <= one:
            break
        for f in local:
            degree = [a+b for a,b in zip(state[0],f[0])]
            if min(degree) >= 2 and degree.count(2) == 2 and merge(bag,state,f) is not None:
                one = cap
                break
    print('Exactly one private marked region: maximum private order',one)
    cut = {i: (1<<sum(w >= i for w,_ in compat.rows))-1 for i in range(32)}
    def high(i):
        return cut[max(i,0)] if i <= 30 else 0
    def at_most(i):
        return compat.full ^ high(i+1)
    def degree_required(v,d):
        data = bytearray((len(compat.rows)+7)//8)
        for i,(_,st) in enumerate(compat.rows):
            if st[0][v] >= d:
                data[i//8] |= 1 << (i%8)
        return int.from_bytes(data,'little')
    enough = [[degree_required(v,d) for d in range(4)] for v in range(4)]
    best = threshold-1
    record = None
    tested = 0
    for a,state in candidates:
        if 3*a <= best:
            break
        for f in local:
            left = merge(bag,state,f)
            if left is None:
                continue
            neighbors = compat.allowed(left[1]) & at_most(a) & high((best+2-a)//2)
            while neighbors:
                bit = neighbors & -neighbors
                b, y = compat.rows[bit.bit_length()-1]
                neighbors -= bit
                if a+2*b <= best:
                    break
                degree = tuple(min(3,m+n) for m,n in zip(left[0],y[0]))
                if min(degree) >= 2 and degree.count(2) == 1 and a+b > best:
                    best = a+b
                    record = (a,b)
                third = at_most(b) & high(best+1-a-b)
                for v,d in enumerate(degree):
                    third &= enough[v][3-d]
                if not third:
                    continue
                tested += 1
                both = merge(bag,left,y,True)
                third &= compat.allowed(both[1])
                if third:
                    c = compat.rows[(third & -third).bit_length()-1][0]
                    best = a+b+c
                    record = (a,b,c)
                    print('Feasible capped private order',best,'arms',record,flush=True)
    print('Pairs closed with edges and tested against third branch',tested)
    print('Two or three private marked regions: best private order >=',threshold,
          'is',best if record else 'absent',record or '')
    if threshold == 12:
        assert one == 11 and record is None


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--close',type=int,default=12,metavar='MIN_PRIVATE_ORDER')
    args = parser.parse_args()
    closed_bound(args.close)
