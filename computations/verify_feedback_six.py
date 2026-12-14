"""Count the blue edges compatible with a red projection on six vertices."""

from itertools import combinations, permutations


VERTICES = range(6)
EDGES = list(combinations(VERTICES, 2))
BITS = {edge: 1 << i for i, edge in enumerate(EDGES)}


def edge_bit(x, y):
    return BITS[tuple(sorted((x, y)))]


def cycle_obstructions():
    # An edge of a simple projected cycle has weight 1 if red and 2
    # if blue. The actual cycle length is twice the total weight.
    obstructions = set()
    for size in range(3, 7):
        for cycle in permutations(VERTICES, size):
            if min(cycle) != cycle[0] or cycle[1] > cycle[-1]:
                continue
            edges = [edge_bit(x, cycle[i - 1]) for i, x in enumerate(cycle)]
            complete = sum(edges)
            for target in (4, 8):
                blue_count = target - size
                if not 0 <= blue_count <= size:
                    continue
                for subset in combinations(edges, blue_count):
                    blue = sum(subset)
                    obstructions.add((complete ^ blue, blue))
    return sorted(obstructions)


def solve():
    obstructions = cycle_obstructions()
    forbidden_red = [r for r, b in obstructions if not b]
    permutations_of_edges = [
        [edge_bit(p[x], p[y]) for x, y in EDGES] for p in permutations(VERTICES)
    ]
    by_size = {}
    seen = set()
    for red in range(1 << len(EDGES)):
        count = red.bit_count()
        if count < 5 or red in seen or any(red & r == r for r in forbidden_red):
            continue
        indices = [i for i in range(len(EDGES)) if red & (1 << i)]
        for p in permutations_of_edges:
            seen.add(sum(p[i] for i in indices))
        forbidden_blue = {b for r, b in obstructions if red & r == r}
        possible = sum(bit for bit in BITS.values() if bit not in forbidden_blue)
        maximum = 0
        # Red and blue edges may have the same endpoints. Their two-edge
        # circuit would have actual length 6 and creates no obstruction.
        blue = possible
        while blue:
            if blue.bit_count() > maximum and not any(
                blue & b == b for b in forbidden_blue
            ):
                maximum = blue.bit_count()
            blue = (blue - 1) & possible
        previous_count, previous_max = by_size.get(count, (0, 0))
        by_size[count] = (previous_count + 1, max(previous_max, maximum))
    return by_size


if __name__ == "__main__":
    table = solve()
    print("red edges, red isomorphism classes, maximum blue edges")
    for count, row in sorted(table.items()):
        print(count, *row)
    assert table == {5: (12, 5), 6: (11, 4), 7: (4, 2)}
