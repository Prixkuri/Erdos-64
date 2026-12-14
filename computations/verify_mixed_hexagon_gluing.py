"""Small balanced base cycles in gluings of hexagons and theta(3,3,3) blocks."""

from itertools import product


# (entry bit, exit bit, internal length, visits unused middle edge)
ROUTES = {
    'H': ((0, 0, 1, False), (1, 1, 3, True)),
    'T': tuple((s, t, 2 + 3 * (s ^ t), s != t)
               for s, t in product((0, 1), repeat=2)),
}


def route_summaries(word, double_chord):
    n = len(word)
    summaries = set()
    for steps in product(*(ROUTES[letter] for letter in word)):
        uses = [step[3] for step in steps]
        if double_chord:
            if (uses[0] and uses[2]) or (uses[1] and uses[3]):
                continue
        elif uses[0]:
            continue  # Fix one end of the possible chord to a short route.
        length = sum(step[2] for step in steps)
        mismatch = sum((steps[i][1] ^ steps[(i+1) % n][0]) << i for i in range(n))
        summaries.add((length, mismatch))
    return summaries


def check(n, double_chord=False):
    cases = 0
    for word in product('HT', repeat=n):
        summaries = route_summaries(word, double_chord)
        baseline = n + word.count('T')
        for z in range(1 << n):
            if (baseline + z.bit_count()) % 2:
                continue
            for internal, mismatch in summaries:
                length = internal + (z ^ mismatch).bit_count()
                if length >= 4 and length & (length - 1) == 0:
                    break
            else:
                raise AssertionError((word, z, double_chord))
            cases += 1
    return cases


if __name__ == '__main__':
    for n in range(3, 8):
        print(n, 'one fixed short route:', check(n))
    print(4, 'two chords:', check(4, double_chord=True))
