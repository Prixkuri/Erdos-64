"""Force both 32 and 64 if adding a cubic vertex to a width-three graph avoids 4,8,16."""
import argparse
from collections import deque
from functools import lru_cache
from itertools import combinations

from treewidth_three import Bag, normalize
from treewidth_marked_max import search


class Boundary:
    """The last label is the fixed apex and the other labels may be permuted."""
    def __init__(self, n):
        self.n = n
        self.bag = Bag(n+1)
        self.relabels = [(p[:-1], m) for p,m in self.bag.relabels if p[-1] == n]
        uses_apex = [any(n in path for path in shape) for shape in self.bag.shapes]
        self.shape_mask = [((1 << 16)-1 if marked and COMPACT_APEX else MASK)
                           for marked in uses_apex]
        self.all_cycle = [(i,j, THROUGH_APEX if uses_apex[i] or uses_apex[j] else BANNED)
                          for i,j in self.bag.cycle_pairs]
        self.all_forest = self.bag.forest_pairs

    def relabel(self,d,p):
        return {(tuple(d[i] for i in perm),tuple(p[i] for i in order))
                for perm,order in self.relabels}

    def local(self, edges):
        from treewidth_three import trace
        deg = tuple(min(3,sum(i in e for e in edges)) for i in range(self.n))
        paths = [0]*len(self.bag.shapes)
        for size in range(len(edges)+1):
            for sub in combinations(edges, size):
                s = trace(sub)
                if s == 'cycle':
                    taboo = THROUGH_APEX if any(self.n in e for e in sub) else BANNED
                    if 1 << size & taboo:
                        return None
                elif s is not None:
                    paths[self.bag.index[s]] |= 1 << size
        return deg, tuple(paths)


# Keeping extra lengths through 63 is harmless and uses one machine word per shape.
BANNED = sum(1 << i for i in (4,8,16,32))
THROUGH_APEX = BANNED
COMPACT_APEX = False
MASK = (1 << 64)-1


@lru_cache(maxsize=65536)
def sums(x,y):
    ans = 0
    while x:
        bit = x & -x
        ans |= y << (bit.bit_length()-1)
        x -= bit
    return ans


def join(bag,left,right):
    d,p = left
    e,q = right
    for i,j,taboo in bag.all_cycle:
        if p[i] and q[j] and sums(p[i],q[j]) & taboo:
            return None
    out = [0]*len(p)
    for i,j,k in bag.all_forest:
        if p[i] and q[j]:
            out[k] |= sums(p[i],q[j]) & bag.shape_mask[k]
    return tuple(min(3,x+y) for x,y in zip(d,e)), tuple(out)


def packed(p):
    return int.from_bytes(b''.join(x.to_bytes(8,'little') for x in p), 'little')


class Antichain:
    """Within an exact degree tuple, fewer available path systems dominate more."""
    def __init__(self, bag, dominance):
        self.bag = bag
        self.dominance = dominance
        self.by_degree = {}
        self.canonical = set()

    def add(self,state):
        if state is None:
            return None
        d,p = state
        bits = packed(p)
        row = self.by_degree.setdefault(d,{})
        if bits in row or (self.dominance and any(old & bits == old for old in row)):
            return None
        orbit = self.bag.relabel(d,p)
        canonical = min(orbit)
        for e,q in orbit:
            qb = packed(q)
            other = self.by_degree.setdefault(e,{})
            if self.dominance:
                for old in list(other):
                    if old & qb == qb:
                        self.canonical.discard(other.pop(old))
            other[qb] = canonical
        self.canonical.add(canonical)
        return canonical


def enumerate_one(dominance):
    ordinary = search(regular_only=True)
    bags = {n:Boundary(n) for n in (3,4)}
    orig = {n:Bag(n) for n in (3,4)}
    small,large = bags[3],bags[4]
    def embed(n,s):
        d,p = s
        q = [0]*len(bags[n].bag.shapes)
        for i,shape in enumerate(orig[n].shapes):
            q[bags[n].bag.index[shape]] = p[i]
        return d,tuple(q)
    regular = {n:[embed(n,s) for s in ordinary.labels[n]] for n in (3,4)}
    stars = [(ends,large.local(tuple((i,3) for i in ends)),
              large.local(tuple((i,3) for i in ends)+((3,4),)))
             for k in range(4) for ends in combinations(range(3),k)]
    lift,drop = [],[]
    for s in small.bag.shapes:
        lifted = normalize(tuple(tuple(4 if i==3 else i for i in p) for p in s))
        lift.append(large.bag.index[lifted])
    for i,s in enumerate(large.bag.shapes):
        if all(3 not in (p[0],p[-1]) for p in s):
            lower = normalize(tuple(tuple(3 if j==4 else j for j in p if j!=3) for p in s))
            drop.append((i,small.bag.index[lower]))
    one = {n:Antichain(bags[n],dominance) for n in (3,4)}
    todo = deque()
    def add(n,s):
        q = one[n].add(s)
        if q is not None:
            todo.append((n,q))
    def forget(s,first):
        for d,p in large.relabel(*s):
            for ends,base,stem in stars:
                deg = d[3]+len(ends)
                if (first and deg!=2) or (not first and deg<3):
                    continue
                both = join(large,(d,p),stem if first else base)
                if both is not None:
                    q = [0]*len(small.bag.shapes)
                    for i,j in drop:
                        q[j] |= both[1][i]
                    add(3,(both[0][:3],tuple(q)))
    for n,s in ordinary.states:
        if n==4:
            forget(embed(n,s),True)
    while todo:
        n,s = todo.popleft()
        if s not in one[n].canonical:
            continue
        if n==3:
            q = [0]*len(large.bag.shapes)
            for i,j in enumerate(lift):
                q[j] = s[1][i]
            add(4,(s[0]+(0,),tuple(q)))
        else:
            forget(s,False)
            for other in regular[4]:
                add(4,join(large,s,other))
    print('one-stem states', *(len(one[n].canonical) for n in (3,4)), flush=True)
    pure = set()
    for d,p in one[3].canonical:
        q = [0]*len(large.bag.shapes)
        for i,j in enumerate(lift):
            q[j] = p[i]
        pure.update(large.relabel(d+(0,),tuple(q)))
    return large,regular[4],one[4],list(pure)


class Compatibility:
    """Use one integer as the set of all permissible right-hand parts."""
    def __init__(self,bag,states):
        self.states = states
        self.all = (1 << len(states))-1
        self.by_shape = [{} for s in bag.bag.shapes]
        self.degree = [[0]*4 for _ in range(bag.n)]
        for v,(d,p) in enumerate(states):
            bit = 1 << v
            for a,dv in enumerate(d):
                for need in range(dv+1):
                    self.degree[a][need] |= bit
            for j,lengths in enumerate(p):
                if lengths:
                    row = self.by_shape[j]
                    row[lengths] = row.get(lengths,0) | bit
        self.pairs = bag.all_cycle

    @lru_cache(maxsize=16000)
    def bad(self,j,lengths,taboo):
        blocked = 0
        for other, group in self.by_shape[j].items():
            if sums(lengths,other) & taboo:
                blocked |= group
        return blocked

    def allowed(self,left,finish=False):
        d,p = left
        allowed = self.all
        if finish:
            for a,dv in enumerate(d):
                allowed &= self.degree[a][3-dv]
        for i,j,taboo in self.pairs:
            if p[i] and self.by_shape[j]:
                allowed &= ~self.bad(j,p[i],taboo)
                if not allowed:
                    break
        return allowed


def test(dominance=True):
    bag,regular,one,pure = enumerate_one(dominance)
    candidates = Compatibility(bag,pure)
    edges = tuple(combinations(range(4),2))
    fillers = {}
    for k in range(4):
        local = set()
        for roots in combinations(range(4),k):
            stems = tuple((v,4) for v in roots)
            for r in range(7):
                for chosen in combinations(edges,r):
                    s = bag.local(chosen+stems)
                    if s is not None:
                        local.add(s)
        fillers[k] = list(local)
    finals = [Compatibility(bag,fillers[k]) for k in range(4)]
    # Cross-check indexed rejections and degree tests against full pairwise joins.
    for i,left in enumerate(sorted(one.canonical)[::271]):
        for index in [candidates,*finals]:
            compatible = index.allowed(left)
            complete = index.allowed(left,True)
            for j in range(i % 5,len(index.states),max(1,len(index.states)//31)):
                actual = join(bag,left,index.states[j])
                assert bool(compatible >> j & 1) == (actual is not None)
                assert bool(complete >> j & 1) == (actual is not None and min(actual[0]) >= 3)
    for k,states in [(0,regular),(1,one.canonical)]:
        if any(finals[3-k].allowed(s,True) for s in states):
            raise RuntimeError(f'Accept with {k} private stems')
    two = Antichain(bag,dominance)
    pairs = 0
    for left in one.canonical:
        choices = candidates.allowed(left)
        while choices:
            bit = choices & -choices
            right = pure[bit.bit_length()-1]
            choices -= bit
            both = join(bag,left,right)
            assert both is not None
            two.add(both)
            pairs += 1
    print('pure labeled one-stem parts',len(pure),'surviving pairs',pairs,
          'two-stem states',len(two.canonical),flush=True)
    for s in two.canonical:
        if finals[1].allowed(s,True):
            raise RuntimeError('Accept with two private stems')
        for local in fillers[0]:
            left = join(bag,s,local)
            if left is not None and candidates.allowed(left,True):
                raise RuntimeError('Accept with three private stems')
    print('EMPTY with 0, 1, 2, or 3 private stems')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-dominance',action='store_true',help='retain every distinct reached signature')
    parser.add_argument('--fourth',type=int,choices=(32,64),default=32,
                        help='the additional cycle length to exclude')
    parser.add_argument('--avoid-apex',action='store_true',
                        help='require the cycle of the fourth length to avoid the apex')
    parser.add_argument('--compact-apex',action='store_true',
                        help='in --avoid-apex mode, discard open paths through the apex of total length 16 or more')
    args = parser.parse_args()
    BANNED = sum(1 << i for i in (4,8,16,args.fourth))
    THROUGH_APEX = sum(1 << i for i in (4,8,16)) if args.avoid_apex else BANNED
    if args.compact_apex and not args.avoid_apex:
        parser.error('--compact-apex requires --avoid-apex')
    COMPACT_APEX = args.compact_apex
    test(not args.no_dominance)
