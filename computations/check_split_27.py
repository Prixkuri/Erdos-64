"""Check equal-length thetas in split graphs for all generating pairs of order-27 groups."""

from collections import defaultdict
from itertools import product


def group_table(kind):
    if kind == "heisenberg":
        values = list(product(range(3), repeat=3))

        def mul(a, b):
            return ((a[0]+b[0]) % 3, (a[1]+b[1]) % 3,
                    (a[2]+b[2]+a[0]*b[1]) % 3)
    else:
        values = list(product(range(9), range(3)))

        def mul(a, b):
            factor = 1 if kind == "abelian" else 4**a[1]
            return ((a[0]+factor*b[0]) % 9, (a[1]+b[1]) % 3)

    ids = {a: i for i, a in enumerate(values)}
    return [[ids[mul(a, b)] for b in values] for a in values]


def ordered_transitions(table, x, y):
    order = [0]
    ids = {0: 0}
    out = []
    for v in order:
        step = []
        for t in (x, y):
            w = table[v][t]
            if w not in ids:
                ids[w] = len(order)
                order.append(w)
            step.append(ids[w])
        out.append(tuple(step))
    return tuple(out) if len(order) == len(table) else None


def split_graph(transitions):
    adj = [set() for _ in range(2 * len(transitions))]
    for v, xy in enumerate(transitions):
        for layer, w in enumerate(xy):
            a, b = 2*v + layer, 2*w + layer
            adj[a].add(b)
            adj[b].add(a)
        adj[2*v].add(2*v+1)
        adj[2*v+1].add(2*v)
    assert all(len(neighbours) == 3 for neighbours in adj)
    return tuple(tuple(sorted(neighbours)) for neighbours in adj)


def theta(adj, length):
    # Left translation moves a first endpoint to group coordinate 1.
    for root in (0, 1):
        endpoints = defaultdict(lambda: defaultdict(list))

        def visit(v, path, visited):
            for w in adj[v]:
                bit = 1 << w
                if visited & bit:
                    continue
                if len(path) == length:
                    endpoints[w][path[1]].append((visited ^ (1 << root), path + (w,)))
                else:
                    visit(w, path + (w,), visited | bit)

        visit(root, (root,), 1 << root)
        for by_start in endpoints.values():
            if len(by_start) != 3:
                continue
            first, second, third = sorted(by_start.values(), key=len)
            for amask, a in first:
                for bmask, b in second:
                    if amask & bmask:
                        continue
                    for cmask, c in third:
                        if not (amask | bmask) & cmask:
                            paths = (a, b, c)
                            check_theta(adj, paths, length)
                            return paths
    return None


def check_theta(adj, paths, length):
    assert all(p[0] == paths[0][0] and p[-1] == paths[0][-1] for p in paths)
    assert paths[0][0] != paths[0][-1]
    for p in paths:
        assert len(set(p)) == len(p) == length+1
        assert all(y in adj[x] for x, y in zip(p, p[1:]))
    assert len({v for p in paths for v in p[1:-1]}) == 3*(length-1)


WORD_TRIPLES = (
    ("0110220110110110", "1011010110110202", "2011010110110201"),
    ("01011010", "11101102", "20110111"),
    ("01010220", "10110111", "22020222"),
    ("01010101", "11111020", "22011022"),
)


def word_path(params, word, first_layer, signs):
    u, v, w = params
    i = j = k = 0
    layer = first_layer
    path = [(i, j, k, layer)]
    for symbol in word:
        if symbol == "0":
            layer = 1-layer
        else:
            d = signs[layer] * (1 if symbol == "1" else -1)
            if layer == 0:
                carry, i = divmod(i + d, 3)
                k = (k + d*j*w + carry*u) % 3
            else:
                carry, j = divmod(j + d, 3)
                k = (k + carry*v) % 3
        path.append((i, j, k, layer))
    return path


def fixed_words_work(params, words, first_layer, signs):
    paths = [word_path(params, word, first_layer, signs) for word in words]
    length = len(words[0])
    if any(len(p) != length+1 or len(set(p)) != length+1 for p in paths):
        return False
    return (len({p[-1] for p in paths}) == 1
            and len({v for p in paths for v in p[1:-1]}) == 3*(length-1))


def check_fixed_words():
    checked = 0
    for params in product(range(3), repeat=3):
        if not any(params):
            continue
        assert any(fixed_words_work(params, words, layer, signs)
                   for words in WORD_TRIPLES for layer in (0, 1)
                   for signs in product((-1, 1), repeat=2)), params
        checked += 1
    print("fixed word triples", len(WORD_TRIPLES), "normal forms covered", checked)


def main():
    check_fixed_words()
    for kind in ("abelian", "heisenberg", "semidirect"):
        table = group_table(kind)
        cases = {}
        count = 0
        for x, y in product(range(1, 27), repeat=2):
            transitions = ordered_transitions(table, x, y)
            if transitions is None:
                continue
            count += 1
            if transitions not in cases:
                adj = split_graph(transitions)
                for length in (8, 16):
                    if theta(adj, length):
                        cases[transitions] = length
                        break
                else:
                    raise AssertionError((kind, x, y))
        histogram = {length: list(cases.values()).count(length) for length in (8, 16)}
        assert count == 432  # 48 ordered bases modulo Frattini, with 3^2 lifts each
        print(kind, "generating pairs", count, "different tables", len(cases), histogram)


if __name__ == "__main__":
    main()
