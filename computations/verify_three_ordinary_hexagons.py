"""Complete the edge 1-2 to a six-cycle through a new edge at vertex 2."""


def make_patch():
    graph = [{(i - 1) % 12, (i + 1) % 12} for i in range(12)]
    graph.append({0, 4, 8})
    for i in graph[12]:
        graph[i].add(12)
    return graph


def path_lengths(graph, start, end):
    def visit(x, used):
        if x == end:
            yield len(used) - 1
            return
        for y in graph[x] - used:
            yield from visit(y, used | {y})

    return set(visit(start, {start}))


def extensions(start, end):
    graph = make_patch()
    forbidden = {3, 4, 5, 8, 16}
    answers = []

    def search(path):
        if len(path) == 6:
            answers.append(tuple(path))
            return
        current = path[-1]
        choices = [end] if len(path) == 5 else range(len(graph) + 1)
        for y in choices:
            if y in path or (y == end and len(path) != 5):
                continue
            if len(path) == 1 and y in graph[start]:
                continue
            fresh = y == len(graph)
            if fresh:
                graph.append(set())
            new_edge = y not in graph[current]
            valid = True
            if new_edge:
                valid = len(graph[current]) < 3 and len(graph[y]) < 3
                if valid and not fresh:
                    valid = all(length + 1 not in forbidden
                                for length in path_lengths(graph, current, y))
            if valid:
                if new_edge:
                    graph[current].add(y)
                    graph[y].add(current)
                search(path + [y])
                if new_edge:
                    graph[current].remove(y)
                    graph[y].remove(current)
            if fresh:
                graph.pop()

    search([start])
    return answers


if __name__ == "__main__":
    patch = make_patch()
    for start in (1, 2):
        for width in (1, 2):
            possible = []
            for end in range(12):
                if end == start or len(patch[end]) == 3:
                    continue
                if width == 1 and end in patch[start]:
                    continue
                if all(d + width not in (3, 4, 5, 8, 16)
                       for d in path_lengths(patch, start, end)):
                    possible.append(end)
            expected = {1: [6], 2: [7, 9]}[start] if width == 2 else []
            assert possible == expected
            print(f"From {start}, ear length {width}: {possible}")
    for end, expected in ((1, (2, 13, 7, 6, 14, 1)), (3, (2, 13, 9, 10, 14, 3))):
        result = extensions(2, end)
        assert result == [expected]
        print(f"From 2 to {end}, five-step paths: {result}")
