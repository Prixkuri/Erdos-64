"""Check the five class-two coordinate certificates used for a central lift."""

from itertools import combinations, product


PLUS = "0101201210102102"
MINUS = "0102012010121021"
ORDER_THREE = "0101020101202012"

# case, word, translating group coordinate, forward edge time, reverse edge time
CASES = [
    ("large", PLUS, (0, 1, 2), 6, 3),
    ("outside", PLUS, (-1, -1, 1), 8, 13),
    (1, PLUS, (-1, -1, 1), 8, 13),
    (2, MINUS, (1, 1, 2), 10, 5),
    (0, ORDER_THREE, (3, 0, -2), 2, 11),
]


def multiply(first, second):
    x, y, z = first
    u, v, w = second
    return (x + u, y + v, z + w + y * u)


def walk(word):
    vertices = [(0, 0, 0)]
    for time, label in enumerate(word):
        sign = (-1) ** time
        step = (sign if label == "1" else 0, sign if label == "2" else 0, 0)
        vertices.append(multiply(vertices[-1], step))
    return vertices


def equal(first, second, case):
    dx, dy, dz = (a - b for a, b in zip(first, second))
    if case == "large":
        return dx == dy == dz == 0
    if dy or dx % 3:
        return False
    if case == "outside":
        return dx == 0 and dz % 3 == 0
    return (dz + case * (dx // 3)) % 3 == 0


for case, word, shift, i, j in CASES:
    path = walk(word)
    assert equal(path[0], path[-1], case)
    points = path[:-1]
    translated = [multiply(shift, p) for p in points]
    all_points = points + translated
    widths = [max(values) - min(values) for values in zip(*all_points)]
    if case == "large":
        assert max(widths) < 5
    else:
        assert widths[1] < 3
        if case == "outside":
            assert widths[0] < 6

    for first, second in combinations(range(16), 2):
        if first % 2 == second % 2:
            assert not equal(points[first], points[second], case)
    intersections = [(k, l) for k, l in product(range(16), repeat=2)
                     if k % 2 == l % 2 and equal(points[k], translated[l], case)]
    assert i % 2 == 0 and j % 2 == 1 and word[i] == word[j]
    assert intersections == [(i, (j + 1) % 16), (i + 1, j)]
    print(f"{case}: spans={widths}, opposite shared edge={intersections}")
