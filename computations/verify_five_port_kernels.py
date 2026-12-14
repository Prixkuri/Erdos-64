"""Check the small three-connected kernels in the five-port path-length lemma."""

from itertools import combinations, combinations_with_replacement, permutations
from math import gcd


def kernels(order):
    pairs = list(combinations(range(order), 2))
    edge_bit = {e: 1 << i for i, e in enumerate(pairs)}
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
        adj = [set() for _ in range(order)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        if min(map(len, adj)) < 3:
            continue
        for a, b in combinations(range(order), 2):
            remaining = set(range(order)) - {a, b}
            reached = {min(remaining)}
            queue = list(reached)
            for x in queue:
                for y in adj[x] & (remaining - reached):
                    reached.add(y)
                    queue.append(y)
            if reached != remaining:
                break
        else:
            for perm in permutations(range(order)):
                seen.add(sum(edge_bit[tuple(sorted((perm[a], perm[b])))]
                             for a, b in edges))
            yield edges


def path_lengths(adj, start, end):
    lengths = set()

    def visit(x, visited, length):
        if x == end:
            lengths.add(length)
            return
        for y in adj[x]:
            if y not in visited:
                visited.add(y)
                visit(y, visited, length + 1)
                visited.remove(y)

    visit(start, {start}, 0)
    return lengths


def subdivide(order, edges, selected):
    adj = [set() for _ in range(order + len(selected))]
    next_port = order
    for i, (a, b) in enumerate(edges):
        for _ in range(selected.count(i)):
            adj[a].add(next_port)
            adj[next_port].add(a)
            a = next_port
            next_port += 1
        adj[a].add(b)
        adj[b].add(a)
    return adj


def has_short_cycle(adj):
    for u, v in combinations(range(len(adj)), 2):
        common = adj[u] & adj[v]
        if (v in adj[u] and common) or len(common) >= 2:
            return True
    return False


def adjustable(adj, s, t):
    lengths = path_lengths(adj, s, t)
    return gcd(*(x - min(lengths) for x in lengths)) in (1, 2)


def check(order):
    bases = assignments = girth_five = failures = 0
    smallest_good_count = 10
    for edges in kernels(order):
        bases += 1
        for selected in combinations_with_replacement(range(len(edges)), 5):
            assignments += 1
            adj = subdivide(order, edges, selected)
            if has_short_cycle(adj):
                continue
            girth_five += 1
            good = 0
            for s, t in combinations(range(order, order + 5), 2):
                good += adjustable(adj, s, t)
            smallest_good_count = min(smallest_good_count, good)
            if good == 0:
                failures += 1
                print("NO GOOD PAIR", edges, selected)
    return bases, assignments, girth_five, failures, smallest_good_count


def check_rooted(order):
    roots = assignments = girth_five = failures = 0
    for edges in kernels(order):
        for root in edges:
            roots += 1
            rest = [e for e in edges if e != root]
            for selected in combinations_with_replacement(range(len(rest)), 3):
                assignments += 1
                adj = subdivide(order, rest, selected)
                if not has_short_cycle(adj):
                    girth_five += 1
                    if not adjustable(adj, *root):
                        failures += 1
                        print("BAD ROOTED KERNEL", edges, root, selected)
    return roots, assignments, girth_five, failures


if __name__ == "__main__":
    print("order kernels assignments girth>=5 failures minimum_good_pairs")
    for n in (4, 5, 6):
        result = check(n)
        print(n, *result, flush=True)
        assert result[3] == 0
    print("rooted order roots assignments girth>=5 failures")
    for n in (4, 5, 6):
        result = check_rooted(n)
        print(n, *result, flush=True)
        assert result[3] == 0
