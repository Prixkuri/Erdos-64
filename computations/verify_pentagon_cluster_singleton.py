"""Check AAB returns to an exceptional vertex, edge, or triangle."""

from functools import cache
from itertools import combinations, product

from verify_pentagon_cluster_turns import SPECTRA


LENGTHS = {**SPECTRA, "O": (1,), "Z": (2,), "T": (2, 3)}
THETA = dict(zip(combinations(range(5), 2), "CCCCDXYYXD"))
# Each row gives the shape, entry, exits under the fixed rule, and all ports.
BLOCKS = {
    "A": ("pentagon", 0, (1, 4), range(5)),
    "B": ("pentagon", 0, (2, 3), range(5)),
    "middle": ("theta", 0, (1, 3), range(5)),
    "outer": ("theta", 1, (0, 2), range(5)),
    "K": ("subdivided", 0, (1, 2), range(3)),
}


def turn(shape, a, b):
    if shape == "pentagon":
        return "A" if (a - b) % 5 in (1, 4) else "B"
    if shape == "theta":
        return THETA[tuple(sorted((a, b)))]
    return "K"


@cache
def hits_sorted(labels):
    lengths = {0}
    for label in labels:
        lengths = {x + y for x in lengths for y in LENGTHS[label]}
    return any(n >= 4 and n & (n - 1) == 0 for n in lengths)


def hits(labels):
    return hits_sorted(tuple(sorted(labels)))


def verify_root_return_bound(root):
    long_exceptions = set()
    smallest, largest = min(LENGTHS[root]), max(LENGTHS[root])
    for total in range(4):
        for c in range(total + 1):
            d = total - c
            for e in range(3):
                for w in range(1 + int(e != 0)):
                    lower = 2*e + w + 3*c + 2*d + smallest
                    upper = 5*e - w + 7*c + 6*d + largest
                    for x in range(upper // 2 + 1, lower):
                        if x % 7 in (1, 2, 4):
                            long_exceptions.add((c, d, e, w, x))
    # e=w=1 requires the first ordinary turn B. Both chosen phases start at A.
    assert long_exceptions == (set() if root == "O" else {(0, 0, 1, 1, 4)})
    longest = 0
    for phase, ordinary, total in product(range(3), range(6), range(16)):
        b = sum((phase - j) % 3 == 2 for j in range(ordinary))
        a = ordinary - b
        for c in range(total + 1):
            d = total - c
            if not hits(root + "A"*a + "B"*b + "C"*c + "D"*d):
                longest = max(longest, ordinary + total)
    assert longest <= (2 if root == "T" else 6)


def verify_phase(phase, root="O", edge_root=False):
    survivors = []

    def extend(path, labels, ordinary):
        if len(path) == 6:
            return
        pentagon = "AAB"[(phase + ordinary) % 3]
        for kind in (pentagon, "middle", "outer", "K"):
            shape, entry, exits, _ = BLOCKS[kind]
            for index, out in enumerate(exits):
                if index and kind != "outer":
                    continue  # The two choices are exchanged by an entry-fixing symmetry.
                other = exits[1 - index]
                first_turn = turn(shape, entry, out)
                second_turn = turn(shape, entry, other)
                mutual = turn(shape, out, other)
                if not hits(labels + first_turn + root):
                    for other_root in ("OZ" if edge_root else root):
                        if edge_root and root == other_root == "O":
                            continue  # Only one unused port at the starting end of the edge.
                        crossing = root
                        if edge_root:
                            crossing = "O" if other_root == root else "Z"
                        if not hits(labels + second_turn + other_root) and not hits(mutual + crossing):
                            survivors.append((tuple(path), kind, index, 0))
                    for j, (old_kind, old_out) in enumerate(path):
                        old_shape, old_entry, _, ports = BLOCKS[old_kind]
                        for target in set(ports) - {old_entry, old_out}:
                            closing = turn(old_shape, old_out, target)
                            revised = turn(old_shape, old_entry, target)
                            if (not hits(labels[j + 1:] + second_turn + closing)
                                    and not hits(root + labels[:j] + revised + mutual)):
                                survivors.append((tuple(path), kind, index, j + 1, target))
                extend(path + [(kind, out)], labels + first_turn,
                       ordinary + (shape == "pentagon"))

    extend([], "", 0)
    return survivors


if __name__ == "__main__":
    verify_root_return_bound("O")
    verify_root_return_bound("Z")
    verify_root_return_bound("T")
    expected = [
        [((("outer", 2), ("A", 1), ("A", 1), ("B", 2), ("A", 1)), "A", 0, 2, 2)],
        [((("A", 1),), "B", 0, 0)],
        [((("outer", 2),), "B", 0, 0)],
    ]
    for phase, wanted in enumerate(expected):
        result = verify_phase(phase)
        assert result == wanted, result
        print(f"vertex, phase {phase}: {result}")
    edge_survivors = {
        (0, "O"): expected[0],
        (0, "Z"): [],
        (1, "O"): [],
        (1, "Z"): [((("A", 1), ("B", 2), ("A", 1)), "A", 0, 2, 3)],
    }
    for (phase, root), wanted in edge_survivors.items():
        result = verify_phase(phase, root, edge_root=True)
        assert result == wanted, result
        print(f"edge, phase {phase}, return {root}: {result}")
    triangle = verify_phase(1, "T")
    assert triangle == [((("outer", 2),), "A", 0, 0)], triangle
    print(f"triangle, phase 1: {triangle}")
