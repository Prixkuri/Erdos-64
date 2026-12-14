"""Check the two exits at the end of a path with cyclic turn word AAB."""

from itertools import product


def check_phase(phase):
    # Six past blocks would suffice after the length calculation in the proof.
    end = 6
    n = 5 * (end + 1)
    graph = [set() for _ in range(n)]

    def port(block, offset):
        return 5 * block + offset % 5

    def step(block):
        return 2 if (block - end + phase) % 3 == 2 else 1

    def join(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for block in range(end + 1):
        for j in range(5):
            join(port(block, j), port(block, j + 1))
        if block < end:
            join(port(block, step(block)), port(block + 1, 0))

    def creates_power(u, v):
        def path(last, length, seen):
            for w in graph[last]:
                if w == v:
                    cycle = length + 2
                    if cycle >= 4 and cycle & (cycle - 1) == 0:
                        return True
                elif w not in seen and path(w, length + 1, seen | {w}):
                    return True
            return False

        return path(u, 0, {u})

    targets = [(k, j) for k in (2, 3, 5) for j in range(5)]
    survivors = []
    for exits in product(targets, repeat=2):
        added = []
        for sign, (k, j) in zip((1, -1), exits):
            u, v = port(end, sign * step(end)), port(end + 1 - k, j)
            if creates_power(u, v):
                break
            join(u, v)
            added.append((u, v))
        else:
            survivors.append(exits)
        for u, v in added:
            graph[u].remove(v)
            graph[v].remove(u)
    return survivors


if __name__ == '__main__':
    for phase in range(3):
        survivors = check_phase(phase)
        expected = [((3, 1), (3, 1))] if phase == 2 else []
        assert survivors == expected, (phase, survivors)
        print(f'phase {phase}: {survivors}')
