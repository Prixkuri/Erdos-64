"""Check the three-hexagon patch with one or two exceptional degree-two points."""

from itertools import combinations
from verify_rooted_triangle_cores import lengths
from verify_three_hexagon_patch import initial_patch, possible_extensions


def levels(initial, order, patch, allowed=lambda graph: True):
    states = {initial}
    sizes = [len(states)]
    for u in order:
        states = {new for graph in states for new in possible_extensions(graph, u, patch[u])
                  if allowed(new)}
        sizes.append(len(states))
        if not states:
            break
    return sizes


def verify():
    patch = initial_patch()
    # If a single exceptional point is a midpoint, rotate it to 11.
    one = levels(patch, (5, 8, 4, 6, 7, 9, 10), patch)
    assert one == [1, 26, 12, 9, 2, 2, 2, 0]

    both = {}
    order = (5, 8, 11, 4, 6, 7, 9, 10, 12)
    for a, b in combinations(range(4, 13), 2):
        def compatible(state):
            if len(state[a]) != 2 or len(state[b]) != 2:
                return False
            graph = [set(row) for row in state]
            # Reinstating ab can create a triangle, but not 4, 6, 8 or 16.
            return not (lengths(graph, a, b) & {1, 3, 5, 7, 15})

        if not compatible(patch):
            continue
        both[a, b] = levels(patch, (u for u in order if u not in (a, b)), patch, compatible)
        assert both[a, b][-1] == 0
    assert len(both) == 18
    return one, both


if __name__ == '__main__':
    one, both = verify()
    print('One missing midpoint:', one)
    for pair, sizes in both.items():
        print('Two missing points:', pair, sizes)
