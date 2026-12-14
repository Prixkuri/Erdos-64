"""Certify the simple-quotient nonagon factor theorem with four possible returns."""

from functools import lru_cache

from polygon_factor_returns import distances, extend


PHASES = ((1, 2), (1, 2), (1, 2), (3, 4))
POWERS = sum(1 << (2 ** exponent) for exponent in range(2, 11))


def distance(x):
    return distances(9, x)


def actual_cycle_length(turns, fan):
    """Build the original graph of nine-cycles; search through each fan edge."""
    blocks = max(k for _, k, _ in fan)
    graph = [set() for _ in range(9 * blocks)]

    def join(x, y):
        graph[x].add(y)
        graph[y].add(x)

    for offset in range(blocks):
        base = 9 * offset
        for corner in range(9):
            join(base + corner, base + (corner + 1) % 9)
        if offset:
            join(base, base - 9 + turns[offset - 1])
    for port, k, corner in fan:
        join(port % 9, 9 * (k - 1) + corner)

    for port, k, corner in fan:
        start = port % 9
        end = 9 * (k - 1) + corner

        def path(v, seen, left):
            if v == end:
                return left == 0
            if left == 0:
                return False
            return any(path(w, seen | {w}, left - 1) for w in graph[v] - seen
                       if v != start or w != end)

        for length in (4, 8, 16, 32, 64, 128):
            if length <= len(graph) and path(start, {start}, length - 1):
                return length
    return None


def check_fans(turns, ports):
    """Keep precisely the returns whose single- and double-return cycles miss."""
    lengths = 1
    interior = {}
    for k in range(3, len(turns) + 1):
        lengths = extend(9, lengths, turns[k - 2])
        interior[k] = lengths
    choices = []
    for port in ports:
        candidates = []
        for k, bits in interior.items():
            with_terminal = extend(9, bits, distance(port))
            for corner in range(1, 9):
                if corner == turns[k - 1]:
                    continue
                if not extend(9, with_terminal, distance(corner)) & POWERS:
                    candidates.append((port, k, corner))
        if not candidates:
            return []
        choices.append(candidates)

    def compatible(u, v):
        if u[1] == v[1]:
            return False
        near, far = sorted((u, v), key=lambda x: x[1])
        p, k, a = far
        z, h, b = near
        bits = extend(9, 1, distance(p - z))
        for turn in turns[h:k - 1]:
            bits = extend(9, bits, turn)
        bits = extend(9, bits, distance(a))
        bits = extend(9, bits, distance(turns[h - 1] - b))
        return not bits & POWERS

    witnesses = []

    def search(chosen):
        if len(chosen) == len(ports):
            length = actual_cycle_length(turns, chosen)
            assert length is not None, (turns, chosen)
            witnesses.append(length)
            return
        for option in choices[len(chosen)]:
            if all(compatible(option, older) for older in chosen):
                search(chosen + [option])

    search([])
    return witnesses


@lru_cache(None)
def by_counts(counts):
    bits = 1
    for distance, count in enumerate(counts, 1):
        for _ in range(count):
            bits = extend(9, bits, distance)
    return bits


def verify(phase):
    misses = {}
    for k in range(3, 101):
        high = sum(PHASES[(phase - j) % 4] == (3, 4) for j in range(1, k - 1))
        low = k - 2 - high
        for ones in range(low + 1):
            for threes in range(high + 1):
                counts = (ones, low - ones, threes, high - threes)
                bits = by_counts(counts)
                if any(not extend(9, extend(9, bits, p), e) & POWERS
                       for p in PHASES[phase] for e in range(1, 5)):
                    misses.setdefault(k, []).append(counts)

    # turns[s] is the incoming corner at the block s steps back. Its outgoing
    # corner is zero. At the terminal we use zero for the original incoming edge.
    counts = [0] * 4
    turns = [0]
    ports = [sign * p for p in PHASES[phase] for sign in (-1, 1)]
    leaves = 0
    witnesses = []

    def visit():
        nonlocal leaves
        size = len(turns)
        if any(k > size and any(all(x <= y for x, y in zip(counts, c)) for c in cs)
               for k, cs in misses.items()):
            for turn in PHASES[(phase - size) % 4]:
                turns.append(turn)
                counts[turn - 1] += 1
                visit()
                counts[turn - 1] -= 1
                turns.pop()
        else:
            leaves += 1
            witnesses.extend(check_fans(tuple(turns), ports))

    visit()
    return max(misses), leaves, witnesses


if __name__ == '__main__':
    expected = ((14, 103, 0), (15, 120, 0), (20, 112, 8), (13, 118, 0))
    for phase in range(4):
        last_miss, leaves, witnesses = verify(phase)
        assert (last_miss, leaves, len(witnesses)) == expected[phase]
        print(f'Phase {phase}: last miss {last_miss}, {leaves} suffixes, '
              f'{len(witnesses)} remaining fans, dyadic witnesses {witnesses}.')
