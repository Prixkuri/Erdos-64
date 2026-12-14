"""Check the caps, or print a zero-based edge list: python verify_only16.py --edges 68."""
import argparse
from verify_f6 import H7, H15


# Bit j of entry i records the undirected edge ij. Vertex 0 is the port.
CAP_MASKS = {
    23: [6, 13, 19, 98, 388, 584, 1064, 2320, 4240, 24608, 98368, 139392,
         295168, 18944, 532992, 267264, 3146752, 4720640, 1085440, 4341760,
         2424832, 5308416, 2752512],
    25: [6, 13, 19, 98, 164, 280, 1544, 6160, 24608, 9280, 33344, 82048,
         393344, 66304, 526592, 1180672, 2107392, 299008, 4329472, 10502144,
         21004288, 8978432, 18087936, 19398656, 13631488],
    27: [6, 13, 19, 98, 164, 88, 296, 1552, 6208, 9344, 17024, 37120, 67840,
         393728, 1573888, 2230272, 4722688, 303104, 8527872, 4276224,
         50348032, 75530240, 17367040, 69468160, 38797312, 84934656, 44040192],
    29: [6, 13, 19, 98, 164, 88, 296, 1552, 6208, 9344, 17024, 37120, 67840,
         164352, 787456, 1058816, 2363392, 12591104, 16859136, 35667968,
         71335936, 34144256, 135397376, 335675392, 402915328, 136839168,
         277872640, 54525952, 92274688],
}


def neighbors(order, edges):
    graph = [set() for _ in range(order)]
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def cap31():
    edges = list(H15) + [(u+15, v+15) for u, v in H15]
    edges.extend([(0, 15), (7, 22), (14, 30), (30, 29)])
    return neighbors(31, edges)


def cap33():
    # Petersen outer pentagon, inner pentagram, and spokes.
    base = neighbors(10, [(i, (i+1)%5) for i in range(5)]
                     + [(5+i, 5+(i+2)%5) for i in range(5)]
                     + [(i, i+5) for i in range(5)])
    edges, ports = [], []
    order = 0
    for i in range(10):
        if i == 0:
            block, terminals, size = (), (0, 0, 0), 1
        elif i == 1:
            block, terminals, size = H7, (0, 1, 2), 7
        else:
            block, terminals, size = ((0, 1), (1, 2), (2, 0)), (0, 1, 2), 3
        ports.append(dict(zip(sorted(base[i]), (order+x for x in terminals))))
        edges.extend((order+u, order+v) for u, v in block)
        order += size
    for i, row in enumerate(base):
        for j in sorted(v for v in row if v > i):
            u, v = ports[i][j], ports[j][i]
            if (i, j) == (0, 1):
                edges.extend([(u, order), (order, v)])
            else:
                edges.append((u, v))
    return neighbors(order+1, edges)


def check(graph, port_count):
    assert sorted(map(len, graph)) == [2]*port_count + [3]*(len(graph)-port_count)
    assert all(i != j and i in graph[j] for i, row in enumerate(graph) for j in row)
    reached = {0}
    queue = [0]
    for v in queue:
        new = graph[v] - reached
        reached.update(new)
        queue.extend(new)
    assert len(reached) == len(graph)
    lengths = set()
    for start in range(len(graph)):
        def walk(v, used):
            if len(used) >= 3 and start in graph[v]:
                lengths.add(len(used))
            for w in graph[v] - used:
                if w > start:
                    walk(w, used | {w})
        walk(start, {start})
    assert max(lengths) <= 31
    assert {l for l in lengths if l & (l-1) == 0} == {16}
    print(len(graph), 'vertices;', port_count, 'ports; cycle lengths', sorted(lengths))


def building_blocks():
    caps = {n: [{j for j in range(n) if mask >> j & 1} for mask in masks]
            for n, masks in CAP_MASKS.items()}
    caps.update({31: cap31(), 33: cap33()})
    # Deleting the root triangle of the 23-vertex cap leaves a two-port block.
    middle = [{j-3 for j in row if j >= 3} for row in caps[23][3:]]
    return caps, middle


def construct(n, caps, middle):
    if n < 46 or n % 2:
        raise ValueError("Choose an even order of at least 46.")
    if n == 68:
        graph = [set(row) for row in middle]
        attachment = [i for i, row in enumerate(graph) if len(row) == 2]
        sizes = [23, 25]
    else:
        leaves = max(2, (n+2+33)//34)
        extra = (n-(24*leaves-2))//2
        sizes = []
        for _ in range(leaves):
            step = min(5, extra)
            sizes.append(23+2*step)
            extra -= step
        graph = neighbors(leaves-2, [(i, i+1) for i in range(leaves-3)])
        attachment = [i for i, row in enumerate(graph) for _ in range(3-len(row))]
    roots = []
    for size in sizes:
        cap = caps[size]
        offset = len(graph)
        roots.append(offset + next(i for i, row in enumerate(cap) if len(row) == 2))
        graph.extend({offset+j for j in row} for row in cap)
    bridges = zip(roots, attachment, strict=True) if attachment else [tuple(roots)]
    for u, v in bridges:
        graph[u].add(v)
        graph[v].add(u)
    assert len(graph) == n and all(len(row) == 3 for row in graph)
    return graph


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--edges', type=int, metavar='N', help="generate a graph of order N")
    args = parser.parse_args()
    caps, middle = building_blocks()
    if args.edges is None:
        for graph in caps.values():
            check(graph, 1)
        check(middle, 2)
    else:
        for i, row in enumerate(construct(args.edges, caps, middle)):
            for j in sorted(v for v in row if v > i):
                print(i, j)
