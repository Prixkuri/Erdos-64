"""Independent full-circle CNF check for small orders, using no window reductions."""

from sys import argv
from audit_hamiltonian_span_windows import solve


def audit(n, a, e):
    if n in (4, 8, 16, 32):
        return 0

    def edge(x, y):
        return (x, y) if x < y else (y, x)

    chords = sorted({edge(x, (x + d) % n) for x in range(n) for d in (a, e)})
    ids = {pair: i for i, pair in enumerate(chords, 1)}
    clauses = [[i for pair, i in ids.items() if x in pair] for x in range(n)]
    rounds = 0
    while True:
        model = solve(clauses, len(chords))
        if model is None:
            return rounds
        rounds += 1
        graph = [[((x + 1) % n, 0), ((x - 1) % n, 0)] for x in range(n)]
        for (x, y), i in ids.items():
            if model[i] == 1:
                graph[x].append((y, i))
                graph[y].append((x, i))

        def find_cycle():
            for length in (4, 8, 16, 32):
                if length > n:
                    break
                for start in range(n):
                    def trace(x, remaining, visited, arc_ids):
                        for y, i in graph[x]:
                            extended = arc_ids + ([i] if i else [])
                            if remaining == 1:
                                if y == start:
                                    return extended
                            elif y > start and not (visited >> y & 1):
                                result = trace(y, remaining-1, visited | (1 << y), extended)
                                if result is not None:
                                    return result
                        return None

                    result = trace(start, length, 1 << start, [])
                    if result is not None:
                        return result
            return None

        forbidden = find_cycle()
        if forbidden is None:
            raise AssertionError((n, a, e, [chords[i-1] for i in range(1, len(chords)+1)
                                            if model[i] == 1]))
        # Translate and reflect this concrete cycle. The variable edges of
        # every image cannot be simultaneously selected.
        patterns = set()
        for sign in (-1, 1):
            for k in range(n):
                image = [ids[edge((sign*x+k) % n, (sign*y+k) % n)]
                         for i in forbidden for x, y in [chords[i-1]]]
                patterns.add(tuple(sorted(-i for i in image)))
        clauses.extend(sorted(patterns))


def audit_geometry(limit=501):
    for consecutive in (True, False):
        radius = 13 if consecutive else 27
        width = 8 if consecutive else 13
        multiples = (1, 2, 3, 4) if consecutive else (2, 4)
        references = {}
        checked = 0
        for n in range(6 if consecutive else 5, limit+1, 1 if consecutive else 2):
            for a in range(2, n//2+1-int(consecutive)):
                e = a+1 if consecutive else (n-1)//2
                centers = (0, a, -a) if consecutive else (0, e)
                labels = {}
                geometry = []
                for h in centers:
                    for shift in (0, a, -a, e, -e):
                        for x in range(min(width, n)):
                            actual = (x+h+shift) % n
                            geometry.append(labels.setdefault(actual, len(labels)))
                signature = [n] if n <= 2*radius else []
                for k in multiples:
                    d = k*a % n
                    if 2*d > n:
                        d -= n
                    signature.append(d if abs(d) <= radius else None)
                signature = tuple(signature)
                geometry = bytes(geometry)
                if n <= 8*radius+10:
                    references.setdefault(signature, geometry)
                if references.get(signature) != geometry:
                    raise AssertionError((n, a, e, signature))
                checked += 1
        print(f"width {width}: {checked} parameter pairs, "
              f"{len(references)} signatures, all identifications agree")


if __name__ == "__main__" and argv[1:2] == ["--geometry"]:
    audit_geometry()
elif __name__ == "__main__":
    stop = int(argv[1]) if len(argv) > 1 else 26
    total = rounds = 0
    for n in range(4, stop+1):
        for a in range(2, n//2+1):
            for e in range(a, n//2+1):
                total += 1
                rounds += audit(n, a, e)
    print(f"orders 4 through {stop}, {total} span pairs, {rounds} checked models, zero survivors")
