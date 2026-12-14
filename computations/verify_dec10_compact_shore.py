"""Test two-terminal shore obstructions with a diameter-three (or four) shortcut."""
import sys

import diameter_cycles as dc


def check(k, diameter=3):
    # Search the completed graph WITH the shortcut 0--k. Forbidden cycles
    # and the asserted geodesic are tested WITHOUT that edge.
    seed = [{(i - 1) % (k + 1), (i + 1) % (k + 1)} for i in range(k + 1)]
    original, old_forbidden = dc.forbidden_after_edge, dc.FORBIDDEN
    def rejects(g, u, v):
        g[0].remove(k)
        g[k].remove(0)
        try:
            if original(g, u, v):
                return True
            g[u].add(v)
            g[v].add(u)
            try:
                return dc.distances(g, 0).get(k, k) < k
            finally:
                g[u].remove(v)
                g[v].remove(u)
        finally:
            g[0].add(k)
            g[k].add(0)
    dc.FORBIDDEN = (4, 8) if diameter == 3 else (4, 8, 16)
    if k > 1:
        dc.forbidden_after_edge = rejects
    try:
        closed, nodes, largest = dc.close(seed, [0] * (k + 1), 200000, 45, False, diameter,
                                          low_roots=(0, 1) if k == 1 else ())
    finally:
        dc.forbidden_after_edge = original
        dc.FORBIDDEN = old_forbidden
    print(k, 'closed' if closed else 'unfinished', nodes, largest, flush=True)
    if not closed:
        raise RuntimeError('unexplored branches')


if __name__ == '__main__':
    args = sys.argv[1:]
    diameter = 4 if args[:1] == ['--diameter4'] else 3
    if diameter == 4:
        args = args[1:]
    for k in map(int, args or range(2 * diameter, 0, -1)):
        if k not in range(1, 2 * diameter + 1):
            raise ValueError(k)
        check(k, diameter)
