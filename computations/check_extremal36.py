"""Check McKay's complete sparse6 list of 36-vertex {C4,C8}-extremal graphs.

Usage: python check_extremal36.py c48_n36e61.s6
"""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys


def decode(line):
    if not line.startswith(b":c"):
        raise ValueError("expected a 36-vertex sparse6 record")
    graph = [0] * 36
    bits = "".join(f"{value - 63:06b}" for value in line[2:])
    vertex = 0
    for start in range(0, len(bits) - 6, 7):
        vertex += int(bits[start])
        other = int(bits[start + 1:start + 7], 2)
        if vertex >= 36 or other >= 36:
            break
        if other > vertex:
            vertex = other
        else:
            if other == vertex or graph[vertex] & (1 << other):
                raise ValueError("not simple")
            graph[vertex] |= 1 << other
            graph[other] |= 1 << vertex
    if sum(row.bit_count() for row in graph) != 122:
        raise ValueError("incorrect edge count")
    return graph


def has_16_cycle(graph):
    def search(start, current, used, length):
        if length == 16:
            return bool(graph[current] & (1 << start))
        moves = graph[current] & ~used
        while moves:
            bit = moves & -moves
            moves ^= bit
            if search(start, bit.bit_length() - 1, used | bit, length + 1):
                return True
        return False

    # The least vertex of a 16-cycle on 36 vertices is at most 20.
    return any(search(start, start, (2 << start) - 1, 1) for start in range(21))


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes()
    digest = sha256(data).hexdigest()
    if digest != "f0bb4e0c860f1576e43c462eac5c5a4cd428fcd6a3fd57ebad1fe8c1cccdea5c":
        raise ValueError("unexpected source file SHA-256")
    counts = Counter(has_16_cycle(decode(row)) for row in data.splitlines())
    print(counts)
    if counts != {True: 78616}:
        raise ValueError("the proposed extremal bound failed verification")
