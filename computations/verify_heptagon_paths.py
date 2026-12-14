"""All identifications in the seven required paths outside a cubic heptagon."""


def creates_forbidden_cycle(adj, start, end):
    def walk(v, used, length):
        if v == end:
            return length in (2, 3, 4, 5, 7, 15)
        if length == 15:
            return False
        return any(walk(w, used | {w}, length + 1) for w in adj[v] - used)

    return walk(start, {start}, 0)


def extend(adj, path):
    result = [row.copy() for row in adj]
    while len(result) <= max(path):
        result.append(set())
    for a, b in zip(path, path[1:]):
        if b in result[a]:
            continue
        if len(result[a]) >= 3 or len(result[b]) >= 3:
            return None
        if creates_forbidden_cycle(result, a, b):
            return None
        result[a].add(b)
        result[b].add(a)
    return result


def count():
    initial = [set() for _ in range(14)]
    for i in range(7):
        for j in ((i + 1) % 7, 7 + i):
            initial[i].add(j)
            initial[j].add(i)
    levels = [0] * 8

    def search(i, adj):
        levels[i] += 1
        if i == 7:
            return
        for x in range(14, len(adj) + 1):
            for y in range(14, max(len(adj), x + 1) + 1):
                if x == y:
                    continue
                nxt = extend(adj, (7 + i, x, y, 7 + (i + 2) % 7))
                if nxt is not None:
                    search(i + 1, nxt)

    search(0, initial)
    return levels


if __name__ == '__main__':
    print(count())
