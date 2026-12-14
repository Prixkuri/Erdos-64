"""Independent exhaustive check of chains of cubic forest cells with four ports per side."""
from collections import Counter, defaultdict
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from operator import itemgetter


# With eight available edge ends and cubic degrees, a c-component forest has
# 8-2c physical vertices. A six-vertex subcubic tree is a path, a tripod
# with arm lengths (1,1,3) or (1,2,2), or two adjacent branching vertices.
# The two-component case has either a P3 and a singleton, or two edges.
CORES = (
    (6, ((0,1), (1,2), (2,3), (3,4), (4,5))),
    (6, ((0,1), (0,2), (0,3), (3,4), (4,5))),
    (6, ((0,1), (0,2), (2,3), (0,4), (4,5))),
    (6, ((0,1), (0,2), (0,3), (1,4), (1,5))),
    (4, ((0,1), (1,2))),
    (4, ((0,1), (2,3))),
)
THROUGH_CORES = ((4,((0,1),(1,2),(2,3)),1), (4,((0,1),(0,2),(0,3)),1),
                 (2,(),1), (2,((0,1),),2))


def configurations(n, edges, through=0, left_width=4, right_width=4):
    degree = Counter(v for edge in edges for v in edge)
    stubs = tuple(v for v in range(n) for _ in range(3-degree[v]))
    assert len(stubs) == left_width+right_width-2*through
    degree_classes = [tuple(v for v in range(n) if degree[v]==d) for d in sorted(set(degree[v] for v in range(n)))]
    symmetries=[]
    for blocks in product(*(permutations(block) for block in degree_classes)):
        p=dict(zip((v for block in degree_classes for v in block),(v for block in blocks for v in block)))
        if {tuple(sorted((p[a],p[b]))) for a,b in edges}==set(edges):
            symmetries.append(tuple(p[v] for v in range(n)))
    seen = set()
    actual_left = left_width-through
    for left_stubs in permutations(range(len(stubs)), actual_left):
        left = tuple(stubs[i] for i in left_stubs)
        right = tuple(stubs[i] for i in range(len(stubs)) if i not in left_stubs)
        canonical = min(tuple(p[v] for v in left) + tuple(sorted(p[v] for v in right))
                        for p in symmetries)
        if canonical not in seen:
            seen.add(canonical)
            for positions in combinations(range(left_width), through):
                left_iter = iter(canonical[:actual_left])
                left_ports = tuple(-1-positions.index(i) if i in positions else next(left_iter)
                                   for i in range(left_width))
                right_ports = tuple(-1-i for i in range(through)) + canonical[actual_left:]
                yield left_ports + (None,)*(4-left_width) + right_ports + (None,)*(4-right_width)


def contracted_configurations(cores,left_width=4,right_width=4):
    """Split each degree-r vertex locally into a trivalent tree, then reverse the split."""
    seen = set()
    for n,edges,through in cores:
        ports_list = list(configurations(n, edges, through,left_width,right_width))
        for size in range(1,len(edges)+1):
            for cuts in combinations(edges,size):
                group = list(range(n))
                for a,b in cuts:
                    v,w = group[a],group[b]
                    group = [v if x==w else x for x in group]
                ids = sorted(set(group))
                labels = [ids.index(v) for v in group]
                order = len(ids)
                quotient = [(labels[a],labels[b]) for a,b in edges if (a,b) not in cuts]
                # Compute all relabelings attaining the least uncolored edge list.
                relabel = [(normalize((p[a],p[b]) for a,b in quotient),p)
                           for p in permutations(range(order))]
                basis = min(s for s,p in relabel)
                mappings = [tuple(p[x] for x in labels) for s,p in relabel if s==basis]
                for ports in ports_list:
                    normal = min(tuple(p[v] if v>=0 else v for v in ports[:left_width])
                                 + (None,)*(4-left_width)
                                 + tuple(sorted(p[v] if v>=0 else v for v in ports[4:4+right_width]))
                                 + (None,)*(4-right_width)
                                 for p in mappings)
                    key = (order,basis,normal)
                    if key not in seen:
                        seen.add(key)
                        yield key


def normalize(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


SHAPES = [()] + [(p,) for p in combinations(range(4), 2)]
SHAPES += [((0,i),tuple(j for j in (1,2,3) if j!=i)) for i in (1,2,3)]
INDEX = {shape:i for i,shape in enumerate(SHAPES)}
ORDERINGS = [itemgetter(*(INDEX[normalize((p[a],p[b]) for a,b in shape)] for shape in SHAPES))
             for p in permutations(range(4))]


def routes(n, edges, ports):
    """List all packs of disjoint physical paths with distinct port ends."""
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    paths = []
    for a,start in enumerate(ports):
        if start is None:
            continue
        if start < 0:
            if a<4:
                b = ports.index(start,4)
                paths.append((1 << (n-1-start),(a,b)))
            continue
        stack = [(start, -1, 1 << start)]
        while stack:
            v, parent, mask = stack.pop()
            for b in range(a+1, 8):
                if ports[b] == v:
                    paths.append((mask, (a,b)))
            for w in adj[v]:
                if not mask & (1 << w):
                    stack.append((w,v,mask | (1 << w)))

    def pack(i, used, pairs):
        yield pairs, (used & ((1 << n)-1)).bit_count()
        for j in range(i,len(paths)):
            mask, pair = paths[j]
            if not used & mask:
                yield from pack(j+1, used | mask, pairs + (pair,))
    return pack(0,0,())


def transducer(n, edges, ports, targets=(2,4,8,16)):
    closed = 0
    steps = []
    for local,length in routes(n,edges,ports):
        if not local:
            continue
        mate = {v:w for pair in local for v,w in (pair,pair[::-1])}
        left = {v for v in mate if v<4}
        right = {v for v in mate if v>=4}
        for i,shape in enumerate(SHAPES):
            past = {v:w for pair in shape for v,w in (pair,pair[::-1])}
            if set(past) != left:
                continue
            # Alternate one path in this cell with one path in the prefix.
            # Track each *cell path*, to distinguish one circuit from two.
            seen = set()
            output = []
            for start in sorted(right):
                if start in seen:
                    continue
                v=start
                while True:
                    seen.add(v)
                    v=mate[v]
                    seen.add(v)
                    if v in right:
                        break
                    v=past[v]
                output.append((start-4,v-4))
            if right:
                if len(seen) == len(mate):
                    steps.append((i,INDEX[normalize(output)],length))
            else:
                start = next(iter(mate))
                v = start
                while v not in seen:
                    seen.update((v,mate[v]))
                    v = past[mate[v]]
                if len(seen)==len(mate):
                    for target in targets:
                        if length<=target:
                            closed |= 1 << (32*i + target-length)
    return closed, sorted(set(steps))


def horizon(catalogue, expected):
    start = (1,) + (0,)*9
    frontier = {start}
    counts = []
    groups = defaultdict(list)
    for closed,steps in catalogue:
        groups[closed].append(steps)
    while frontier and len(counts)<len(expected):
        after = set()
        for state in frontier:
            packed = sum(mask << (32*i) for i,mask in enumerate(state))
            for closed, candidates in groups.items():
                if packed & closed:
                    continue
                for steps in candidates:
                    out = list(start)
                    for i,j,length in steps:
                        out[j] |= (state[i] << length) & 0xffffffff
                    after.add(min(perm(out) for perm in ORDERINGS))
        counts.append(len(after))
        print('depth',len(counts),'states',counts[-1],flush=True)
        frontier = after
    assert counts == expected
    return counts


def mixed(left_width=None,higher_degree=False,singletons=False,pseudo=False,cactus_five=False,fixed_four=False,max_through=None):
    # Core size equals the number of true port leaves minus twice the number
    # of components. The list classifies subcubic forests by their leaf count.
    types = {8:CORES,
             7:((5,((0,1),(1,2),(2,3),(3,4))), (5,((0,1),(0,2),(0,3),(3,4))), (3,((0,1),))),
             6:tuple((n,e) for n,e,d in THROUGH_CORES if d==1),
             5:((3,((0,1),(1,2))),), 4:((2,((0,1),)),), 3:((1,()),)}
    if pseudo:
        components={i:[(n,e) for n,e in types[i] if n==i-2]+list(unicyclic(i,5 if cactus_five else 3))
                    for i in range(3,9)}
        for i in components:
            types[i]=components[i].copy()
            for j in range(3,i//2+1):
                pairs=(combinations_with_replacement(components[j],2) if j==i-j else
                       ((x,y) for x in components[j] for y in components[i-j]))
                for (n,e),(m,f) in pairs:
                    types[i].append((n+m,e+tuple((u+n,v+n) for u,v in f)))
    if cactus_five:
        # Girth and the eight-leaf bound force this unique two-cycle core.
        edges=[(0,5)]
        for base in (0,5):
            edges.extend((base+i,base+i+1) for i in range(4))
            edges.append((base,base+4))
        types[8].append((10,normalize(edges)))
    targets=(2,3,4,8,16) if cactus_five else (2,4,8,16)
    length_mask=0xffff if pseudo else 0xffffffff
    widths=(4,) if fixed_four else range(1,5)
    groups={w:defaultdict(list) for w in widths}
    for a in widths:
        for b in widths:
            if singletons:
                for through in range(min(a,b)+1):
                    if a+b-2*through<3:
                        continue
                    for wires in combinations(range(a),through):
                        left=tuple(-1-wires.index(j) if j in wires else 0 for j in range(a))
                        ports=(left+(None,)*(4-a)+tuple(-1-j for j in range(through))+
                               (0,)*(b-through)+(None,)*(4-b))
                        closed,steps=transducer(1,(),ports)
                        groups[a][closed].append((b,steps))
                continue
            source=[]
            bypass_limit=max_through if max_through is not None else 0 if fixed_four else min(a,b)
            for through in range(bypass_limit+1):
                for n,edges in types.get(a+b-2*through,()):
                    source.append((n,edges,through))
                    for ports in configurations(n,edges,through,a,b):
                        closed,steps = transducer(n,edges,ports,targets)
                        groups[a][closed].append((b,steps))
            if higher_degree:
                for n,edges,ports in contracted_configurations(source,a,b):
                    closed,steps=transducer(n,edges,ports)
                    groups[a][closed].append((b,steps))
    print('matrix', [{b:sum(1 for sub in groups[a].values() for w,t in sub if w==b)
                       for b in widths} for a in widths],flush=True)
    order = {w:[perm for p,perm in zip(permutations(range(4)),ORDERINGS)
                if p[w:]==tuple(range(w,4))] for w in widths}
    start=(1,)+(0,)*9
    states={a:({start} if left_width in (None,a) else set()) for a in widths}
    last_nonempty=[0]*4
    for i in range(1,81):
        after={a:set() for a in widths}
        for a in widths:
            for state in states[a]:
                packed=sum(mask << (32*j) for j,mask in enumerate(state))
                for closed, options in groups[a].items():
                    if packed & closed:
                        continue
                    for b,steps in options:
                        out=list(start)
                        for before,end,length in steps:
                            out[end] |= (state[before] << length) & length_mask
                        after[b].add(min(perm(out) for perm in order[b]))
        sizes=tuple(len(after[a]) for a in widths)
        print('mixed depth',i,'states',sizes,flush=True)
        for j,count in zip((w-1 for w in widths),sizes):
            if count:
                last_nonempty[j]=i
        if not any(sizes):
            print('maximum nonempty lengths by right width',last_nonempty,flush=True)
            if not singletons and not pseudo:
                maxima=((0,14,20,22),(14,28,34,36),(20,34,40,42),(22,36,42,44))
                assert tuple(last_nonempty)==maxima[(left_width or 4)-1]
            elif singletons and left_width is None:
                assert last_nonempty==[12,26,29,30]
            return i
        if pseudo and after == states:
            print('nonempty fixed point at consecutive depths',i-1,i,flush=True)
            return
        states=after
    raise RuntimeError('No empty frontier through 80 cells')


@cache
def branches(n):
    """Parenthesis encodings of unordered rooted binary trees with n vertices."""
    if not n:
        return ('',)
    return tuple(sorted({'('+''.join(sorted((x,y)))+')'
                         for i in range((n-1)//2+1)
                         for x in branches(i) for y in branches(n-1-i)}))


def unicyclic(n,girth=3):
    # Remove the unique physical cycle. Each cycle vertex has room for one
    # branch, and its descendants have room for at most two children apiece.
    def rows(k, size):
        if not k:
            if not size:
                yield ()
            return
        for i in range(size+1):
            for tail in rows(k-1,size-i):
                for first in branches(i):
                    yield (first,)+tail
    for k in range(girth,n+1):
        if k in (4,8):
            continue
        for row in rows(k,n-k):
            if row != min(seq[i:]+seq[:i] for seq in (row,row[::-1]) for i in range(k)):
                continue
            edges=[(i,i+1) for i in range(k-1)]+[(0,k-1)]
            new=k
            for base,branch in enumerate(row):
                stack=[base]
                for token in branch:
                    if token=='(':
                        edges.append((stack[-1],new))
                        stack.append(new)
                        new+=1
                    else:
                        stack.pop()
                assert stack==[base]
            assert new==n
            yield n,tuple(edges)


def periodic_pseudoforest():
    """Check both periodic chains of connected pseudoforest cells at width four."""
    edge = ((0, 1),)
    triangle_tail = ((0, 1), (1, 2), (0, 2), (2, 3))
    five_cells = (
        (2, edge, (0, -1, 0, -2), (1, 1, -1, -2)),
        (2, edge, (0, 1, -1, -2), (0, 1, -1, -2)),
        (4, triangle_tail, (0, 3, -1, -2), (1, 3, -2, -1)),
        (4, triangle_tail, (0, -1, 3, -2), (1, 3, -1, -2)),
        (2, edge, (0, 1, -1, -2), (0, -1, 1, -2)),
    )
    check_period(five_cells, 2, {3: 4, 5: 2, 6: 4, 7: 2})
    longer_tail = triangle_tail + ((3, 4), (4, 5))
    four_cells = (
        (6, longer_tail, (3, 4, 0, -1), (5, 5, 1, -1)),
        (6, ((0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (2, 5)),
         (3, 4, 5, -1), (5, 4, 0, -1)),
        (6, longer_tail, (-1, 5, 5, 0), (3, 4, 1, -1)),
        (4, ((0, 1), (1, 2), (2, 3)), (0, 0, 1, -1), (3, 3, 2, -1)),
    )
    check_period(four_cells, 1, {3: 6, 5: 3, 6: 6, 7: 3, 9: 1, 10: 6,
                                 11: 15, 12: 20, 13: 15, 14: 6, 15: 1})


def check_period(cells, bypasses, orbits):
    """Trace every edge, then enumerate short simple cycles with their period coordinates."""
    offsets = [sum(cell[0] for cell in cells[:i]) for i in range(len(cells))]
    adj = [[] for _ in range(sum(cell[0] for cell in cells))]
    def add(v, w, shift):
        assert (v, 0) != (w, shift) and (w, shift) not in adj[v]
        adj[v].append((w, shift))
        adj[w].append((v, -shift))

    covered = set()
    for i, (order, edges, left, right) in enumerate(cells):
        wires = sorted(v for v in left if v < 0)
        assert len(left) == len(right) == 4 and wires == sorted(v for v in right if v < 0)
        assert len(wires) == len(set(wires)) == bypasses
        connected = {0}
        for _ in range(order - 1):
            for v, w in edges:
                if v in connected or w in connected:
                    connected.update((v, w))
        assert connected == set(range(order)) and len(edges) <= order
        for v, w in edges:
            add(offsets[i] + v, offsets[i] + w, 0)
        for slot, v in enumerate(right):
            if v < 0:
                continue
            layer = i
            while True:
                crossing = (layer % len(cells), slot)
                assert crossing not in covered
                covered.add(crossing)
                layer += 1
                j = layer % len(cells)
                _, _, left, following = cells[j]
                w = left[slot]
                if w >= 0:
                    add(offsets[i] + v, offsets[j] + w, layer // len(cells))
                    break
                slot = following.index(w)
    assert len(covered) == 4 * len(cells) and all(len(ns) == 3 for ns in adj)

    # Starting in period zero counts each translation orbit of k-cycles 2k times.
    counts = Counter()
    def walk(start, v, period, visited):
        for w, shift in adj[v]:
            nxt = (w, period + shift)
            if nxt == start and len(visited) >= 3:
                counts[len(visited)] += 1
            elif len(visited) < 16 and nxt not in visited:
                walk(start, *nxt, visited | {nxt})
    for v in range(len(adj)):
        walk((v, 0), v, 0, {(v, 0)})
    assert counts == {k: 2*k*n for k, n in orbits.items()}
    print('cells', len(cells), 'bypasses per cell', bypasses, 'cycle orbits through length 16', orbits)


def pseudoforest():
    tree={3:[(1,())],4:[(2,((0,1),))],5:[(3,((0,1),(1,2)))],8:list(CORES[:4])}
    types={s:tree[s]+list(unicyclic(s)) for s in tree}
    cores=list(types[8])
    for first,second in [*( (x,y) for x in types[3] for y in types[5]),
                         *combinations_with_replacement(types[4],2)]:
        n,e=first; m,f=second
        cores.append((n+m,e+tuple((a+n,b+n) for a,b in f)))
    catalogue=[transducer(n,e,ports) for n,e in cores for ports in configurations(n,e)]
    print('pseudoforest',len(cores),'cores',len(catalogue),'cell types',flush=True)
    assert len(catalogue)==9835
    return horizon(catalogue,[342,45808,68136,29560,16148,6994,2191,1172,559,150,15,1,0])


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--through', action='store_true', help='also allow wires that skip a whole cell')
    cli.add_argument('--higher-degree', action='store_true',
                     help='also allow physical degrees above three')
    cli.add_argument('--vary-width', action='store_true',
                     help='check cubic chains with each cut width independently in 1 through 4')
    cli.add_argument('--singletons',action='store_true',help='only single-vertex cells of degree at least three')
    cli.add_argument('--left-width', type=int, choices=range(1,5),
                     help='fix the left width in the variable-width check')
    cli.add_argument('--pseudo-varying',action='store_true',help='variable-width cubic pseudoforests with bypasses, 16-bit lengths')
    cli.add_argument('--pseudo-periodic',action='store_true',help='direct cycle check of periodic cubic pseudoforest chains with one or two bypasses')
    cli.add_argument('--cactus-five',choices=('fixed','varying'),help='triangle-free cubic cactus layers, fixed four without bypasses or varying width with bypasses')
    cli.add_argument('--pseudo-one',action='store_true',help='four-cut cubic pseudoforest cells with at most one bypass')
    cli.add_argument('--pseudoforest',action='store_true',
                     help='four-cut cubic cells with at most one cycle per component, no bypasses')
    args = cli.parse_args()
    if args.pseudo_one:
        mixed(pseudo=True,fixed_four=True,max_through=1)
        raise SystemExit
    if args.pseudo_periodic:
        periodic_pseudoforest()
        raise SystemExit
    if args.cactus_five:
        mixed(args.left_width,pseudo=True,cactus_five=True,fixed_four=args.cactus_five=='fixed')
        raise SystemExit
    if args.pseudo_varying:
        mixed(args.left_width,pseudo=True)
        raise SystemExit
    if args.pseudoforest:
        pseudoforest()
        raise SystemExit
    if args.vary_width or args.singletons:
        mixed(args.left_width,args.higher_degree,args.singletons)
        raise SystemExit
    catalogue = []
    for i,(n,edges) in enumerate(CORES):
        catalogue.extend(transducer(n,edges,ports) for ports in configurations(n,edges))
        if i==3:
            assert len(catalogue)==690
            horizon(catalogue,[33,889,1318,133,34,0])
    assert len(catalogue)==800
    horizon(catalogue,[42,1506,7860,4438,2292,1125,392,137,30,1,0])
    if args.higher_degree:
        cores = [(*c,0) for c in CORES]
        extras = [transducer(n,edges,ports) for n,edges,ports in contracted_configurations(cores)]
        print('additional contracted cell types',len(extras),flush=True)
        horizon(catalogue+extras,[54,4639,30324,18970,8654,5256,1652,499,174,4,0])
    if args.through:
        for n,edges,skip in THROUGH_CORES:
            catalogue.extend(transducer(n,edges,ports) for ports in configurations(n,edges,skip))
        assert len(catalogue)==928
        horizon(catalogue,[47,1973,19747,51687,77309,90170,92320,84418,68087,50711,
                          36063,26412,20319,14889,9711,6154,4060,2651,1770,1298,981,
                          684,467,331,232,148,94,67,43,18,3,0])
    if args.through and args.higher_degree:
        extras.extend(transducer(n,edges,ports) for n,edges,ports in contracted_configurations(THROUGH_CORES))
        assert len(catalogue)+len(extras)==3865
        horizon(catalogue+extras,[59,5678,74991,238754,398299,486780,506606,467733,
                                384202,290939,211215,152970,114603,85005,58317,37666,
                                23935,15185,9755,6733,4843,3174,1865,1123,727,439,259,
                                171,99,34,3,0])
