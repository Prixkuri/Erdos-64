"""Double-edge chains of the three small theta factors. All lengths exclude external edges."""

from functools import cache
from itertools import combinations, permutations, product


def add_edge(adj, u, v):
    adj.setdefault(u, set()).add(v)
    adj.setdefault(v, set()).add(u)


def make_part(arms, extra=()):
    adj = {}
    n = 2
    for length in arms:
        arm = [0, *range(n, n + length - 1), 1]
        n += length - 1
        for u, v in zip(arm, arm[1:]):
            add_edge(adj, u, v)
    if extra:
        add_edge(adj, *extra)
    ports = tuple(v for v in range(2, n) if v not in extra)
    return adj, ports


PARTS = {}
for name in ("124", "125", "233"):
    arms = tuple(map(int, name))
    PARTS[name] = make_part(arms)
    if name != "124":
        for extra in ((3, 5), (4, 6)):
            PARTS[f"{name}+{extra[0]}{extra[1]}"] = make_part(arms, extra)


def paths(adj, u, v, used):
    """Yield vertex sets of all simple u-v paths, including both ends."""
    if u == v:
        yield used
        return
    for w in adj[u] - used:
        yield from paths(adj, w, v, used | {w})


def path_spectrum(adj, u, v):
    return {len(used) - 1 for used in paths(adj, u, v, {u})}


ENDS = {}
MIDDLES = {}
for name, (adj, ports) in PARTS.items():
    for left in combinations(ports, 2):
        ENDS[name, left] = path_spectrum(adj, *left)
        for right in combinations((p for p in ports if p not in left), 2):
            lengths = set()
            for c, d in (right, right[::-1]):
                for s in paths(adj, left[0], c, {left[0]}):
                    for t in paths(adj, left[1], d, {left[1]}):
                        if s.isdisjoint(t):
                            lengths.add(len(s) + len(t) - 2)
            MIDDLES[name, left, right] = lengths


def join_lengths(first, second):
    return {a + b + 2 for a in first for b in second}


def has_power(lengths):
    return any(n >= 4 and n & (n - 1) == 0 for n in lengths)


@cache
def surviving_chains(k):
    """Tuples of (part name, left port pair, right port pair), empty at the ends."""
    if k == 1:
        return tuple(((name, (), ()),) for name in PARTS)
    if k == 2:
        return tuple(
            ((a, (), p), (b, q, ()))
            for (a, p), (b, q) in product(ENDS, repeat=2)
            if not has_power(join_lengths(ENDS[a, p], ENDS[b, q]))
        )
    if k not in (3, 4):
        raise ValueError("expected one through four parts")

    good = []
    for whole in overlap(k):
        spectrum = ENDS[whole[0][0], whole[0][2]]
        for middle in whole[1:-1]:
            spectrum = join_lengths(spectrum, MIDDLES[middle])
        if not has_power(join_lengths(spectrum, ENDS[whole[-1][:2]])):
            good.append(whole)
    return tuple(good)


def overlap(k):
    """Join two surviving chains of k-1 parts whose common interior agrees."""
    for prefix, suffix in product(surviving_chains(k - 1), repeat=2):
        # Each overlapping part gets the left pair from the prefix and the right
        # pair from the suffix; every pair specified twice must agree.
        whole = [prefix[0]]
        for (a, l, r), (b, s, t) in zip(prefix[1:], suffix[:-1]):
            if a != b or (l and s and l != s) or (r and t and r != t):
                break
            merged = (a, l or s, r or t)
            if merged not in MIDDLES:
                break
            whole.append(merged)
        else:
            yield tuple(whole + [suffix[-1]])


def glue(chain, twists):
    """Return (adj, remaining ports) with vertex IDs (part index, local vertex).

    twists[i] is 0 for matching ports in sorted order and 1 for reverse order.
    """
    if len(twists) != len(chain) - 1 or any(t not in (0, 1) for t in twists):
        raise ValueError("one binary twist is required per double connection")
    adj = {}
    ports = []
    for i, (name, left, right) in enumerate(chain):
        local, candidates = PARTS[name]
        for v, neighbors in local.items():
            adj[i, v] = {(i, w) for w in neighbors}
        ports.extend((i, v) for v in candidates if v not in left and v not in right)
        if i:
            previous = chain[i - 1][2]
            for u, v in zip(previous, left[::-1] if twists[i - 1] else left):
                add_edge(adj, (i - 1, u), (i, v))
    return adj, tuple(ports)


def cycle_spectrum(adj):
    """Direct simple-cycle enumeration used as an independent check."""
    lengths = set()
    for start in adj:
        def visit(v, used):
            for w in adj[v]:
                if w == start and len(used) >= 3:
                    lengths.add(len(used))
                elif w > start and w not in used:
                    visit(w, used | {w})
        visit(start, {start})
    return lengths


def verify():
    chains = [surviving_chains(k) for k in range(1, 5)]
    assert [len(c) for c in chains] == [7, 62, 42, 0]
    for family in chains[:3]:
        for chain in family:
            for twists in product((0, 1), repeat=len(chain) - 1):
                adj, _ = glue(chain, twists)
                assert not has_power(cycle_spectrum(adj))
    candidates = list(overlap(4))
    assert len(candidates) == 48
    for chain in candidates:
        for twists in product((0, 1), repeat=3):
            adj, _ = glue(chain, twists)
            assert 16 in cycle_spectrum(adj)

    # Three parallel edges always contain a winning two-edge subgraph.
    for (a, (_, ports)), (b, (_, other)) in product(PARTS.items(), repeat=2):
        for p in combinations(ports, 3):
            for q in permutations(other, 3):
                pair_sums = (
                    join_lengths(ENDS[a, (p[i], p[j])], ENDS[b, tuple(sorted((q[i], q[j])))])
                    for i, j in combinations(range(3), 2)
                )
                assert any(map(has_power, pair_sums))

    # A triangular ring would survive each of the three ways of opening it.
    bad3 = set(chains[2])
    closed_candidates = 0
    for a, b, c in bad3:
        for x, y in product(ENDS, repeat=2):
            if x[0] != a[0] or y[0] != c[0]:
                continue
            first, last = (a[0], x[1], a[2]), (c[0], c[1], y[1])
            if first not in MIDDLES or last not in MIDDLES:
                continue
            rot1 = ((b[0], (), b[2]), last, (a[0], x[1], ()))
            rot2 = ((c[0], (), y[1]), first, (b[0], b[1], ()))
            closed_candidates += rot1 in bad3 and rot2 in bad3
    assert closed_candidates == 0
    print("Surviving chains of 1, 2, 3, 4 parts:", *(len(c) for c in chains))
    print("Four-part candidates passing both triples:", len(candidates), "(all have a 16-cycle)")
    print("Surviving triangle rings and triple parallel connections: 0")


if __name__ == "__main__":
    verify()
