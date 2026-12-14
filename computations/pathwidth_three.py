"""Decide if a graph of pathwidth at most three and minimum degree three can avoid the given cycle lengths."""
from argparse import ArgumentParser
from itertools import combinations, permutations


def edge_sets(edges):
    for size in range(len(edges)+1):
        yield from combinations(edges, size)


def small_paths(edges):
    """All oriented simple paths, including length-zero paths, on the four labels."""
    adj = [set() for _ in range(4)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    paths = {(i, j): [] for i in range(4) for j in range(4)}
    for i in range(4):
        def visit(v, path):
            paths[i, v].append(path)
            for w in adj[v].difference(path):
                visit(w, path+(w,))
        visit(i, (i,))
    return paths


def templates(edges, output):
    """Split a new boundary path into local edges and at most one old segment."""
    local = small_paths(edges)
    constants = [0]*6
    terms = set()
    closures = set()
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        for via in (0, 1):
            source = 2*k+via
            inside = {k} if via else set()
            for path in local[i, j]:
                if inside.isdisjoint(path[1:-1]):
                    closures.add((source, len(path)-1))
    for skip in range(3):
        s, t = [v for i, v in enumerate(output) if i != skip]
        other = output[skip]
        for path in local[s, t]:
            constants[2*skip + (other in path)] |= 1 << (len(path)-1)
        for i, j in permutations(range(3), 2):
            k = 3-i-j
            for left in local[s, i]:
                for right in local[j, t]:
                    if not set(left).isdisjoint(right):
                        continue
                    outside = set(left + right)
                    for via in (0, 1):
                        if via and k in outside:
                            continue
                        through = other in outside or (via and k == other)
                        terms.add((2*skip+through, 2*k+via, len(left)+len(right)-2))
    return constants, terms, closures


def canonical(degrees, paths):
    return min(tuple(degrees[i] for i in p) + tuple(paths[2*i+j] for i in p for j in (0, 1))
               for p in permutations(range(3)))


def run(forbidden, state_limit, cubic_only):
    target = sum(1 << length for length in forbidden)
    mask = (1 << max(forbidden))-1
    transitions = []
    for z in range(4):
        boundary = tuple(v for v in range(4) if v != z)
        for edges in edge_sets([(z, v) for v in boundary]):
            added = tuple(sum(v in edge for edge in edges) for v in range(4))
            const, terms, closes = templates(edges, boundary)
            transitions.append((z, boundary, added, const, terms,
                                [(i, target >> shift) for i, shift in closes]))
    finish = []
    for edges in edge_sets(list(combinations(range(3), 2))):
        degree = tuple(sum(v in e for e in edges) for v in range(3))
        _, _, closes = templates(edges, (0, 1, 2))
        finish.append((degree, [(i, target >> shift) for i, shift in closes]))
    start = (0,)*9
    reached = {start}
    layer = {start}
    depth = 3
    while layer:
        print(f'{depth} vertices: {len(layer)} new states, {len(reached)} total', flush=True)
        following = set()
        for state in layer:
            degrees = state[:3]+(0,)
            paths = state[3:]
            for added, closes in finish:
                if any(degrees[i]+added[i] < 3 or (cubic_only and degrees[i]+added[i] > 3)
                       for i in range(3)):
                    continue
                if not any(paths[i] & bad for i, bad in closes):
                    print('ACCEPT at', depth, 'vertices', state, added)
                    return 'ACCEPT'
            for z, boundary, added, const, terms, closes in transitions:
                if degrees[z]+added[z] < 3:
                    continue
                if cubic_only and any(degrees[i]+added[i] > 3 for i in range(4)):
                    continue
                if any(paths[i] & bad for i, bad in closes):
                    continue
                result = const.copy()
                for dest, source, shift in terms:
                    result[dest] |= (paths[source] << shift) & mask
                new = canonical([min(3, degrees[i]+added[i]) for i in boundary], result)
                if new not in reached:
                    reached.add(new)
                    following.add(new)
                    if len(reached) >= state_limit:
                        print('UNDECIDED: state limit reached')
                        return 'UNDECIDED'
        layer = following
        depth += 1
    print('EMPTY: all reachable boundary states exhausted')
    return 'EMPTY'


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('powers', nargs='*', type=int, default=[4, 8, 16])
    parser.add_argument('--limit', type=int, default=100000)
    parser.add_argument('--cubic', action='store_true')
    args = parser.parse_args()
    if any(x < 4 or x & (x-1) for x in args.powers):
        parser.error('cycle lengths must be powers of two at least four')
    run(set(args.powers), args.limit, args.cubic)
