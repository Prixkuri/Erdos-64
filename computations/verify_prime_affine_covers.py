"""Recompute color-word and K4-word displacements for affinely acting prime fibers."""

from itertools import combinations, permutations, product


def color_types(k):
    signatures = set()
    for word in product(range(3), repeat=k):
        if any(a == b for a, b in zip(word, word[1:] + word[:1])):
            continue
        counts = tuple(sum((1-2*(j%2)) for j, c in enumerate(word) if c == a)
                       for a in range(3))
        signatures.add(min(tuple(sign*x for x in order)
                           for sign in (1, -1) for order in permutations(counts)))
    return signatures


def offsets(word):
    xy = [(0, 0)]
    for a, b in zip(word, word[1:]):
        x, y = xy[-1]
        e = tuple(sorted((a, b)))
        xy.append((int(e == (1,3))-x, int(e == (2,3))-y))
    return xy


def k4_types(n):
    pairs = set()
    def extend(word):
        if len(word) == n+1:
            if word[0] == word[-1] and word[1] != word[-2]:
                x,y = offsets(word)[-1]
                pairs.add(max((x,y), (-x,-y)))
            return
        for a in range(4):
            if a not in word[-2:]:
                extend(word+[a])
    for start in range(4):
        extend([start])
    return pairs


def inspect_word(text):
    word = tuple(map(int, text))
    assert word[0] == word[-1] and (len(word)-1)%2 == 0
    pts = offsets(word)
    same, opposite = set(), set()
    for i,j in combinations(range(len(word)-1), 2):
        if word[i] != word[j]:
            continue
        x,y = pts[j][0]-pts[i][0], pts[j][1]-pts[i][1]
        if (i-j)%2 == 0:
            same.add(max((x,y),(-x,-y)))
        else:
            s = 1-2*(i%2)
            opposite.add((s*x,s*y))
    return pts[-1], same, opposite


def main():
    assert color_types(4) == {(-2,0,2),(-2,1,1)}
    assert color_types(8) == {(-4,0,4),(-4,1,3),(-4,2,2),(-3,1,2),
                              (-1,0,1),(-3,0,3),(-2,1,1)}
    assert k4_types(4) == {(0,1),(1,-1),(1,0)}
    assert k4_types(8) == {(0,2),(1,-2),(1,1),(2,-2),(2,-1),(2,0)}
    cases = [
        ("012301320", (1,-2), {(0,1)}, {(-1,2)}),
        ("012031230", (-1,-1), {(1,0)}, {(0,0),(1,1)}),
        ("013021320", (2,-1), {(1,0)}, {(-3,1),(-1,0)}),
        ("01201230120132130", (0,0), {(0,1),(1,0),(1,-1)},
         {(-1,-1),(-1,0),(0,-2),(0,-1),(0,0)}),
    ]
    for word, displacement, same, opposite in cases:
        assert inspect_word(word) == (displacement, same, opposite)
    for p in (3,5):
        for t in range(2,p):
            assert t == p-1 or t == 2 or 2*t%p == 1
    print("4/8-step displacements and all four K4 words verified")


if __name__ == "__main__":
    main()
