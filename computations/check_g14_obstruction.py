"""Check obstructions to uniform H15 expansions on three explicit bases.

For the equality case prints a parity certificate in canonical cycle order.
"""
from collections import Counter
from pathlib import Path
from search_f6 import read_graph6, short_cycles

def check(base):
    cycles = sorted(c for c in short_cycles(base, 14) if len(c) == 14)
    counts = Counter(tuple(sorted((c[i-1], v))) for c in cycles for i, v in enumerate(c))
    choices = []
    minima = 0
    for v, neighbors in enumerate(base):
        incidence = {w: counts[tuple(sorted((v, w)))] for w in neighbors}
        low = min(incidence.values())
        minima += low
        choices.append([w for w, count in incidence.items() if count == low])
    maximum = 9 * len(cycles)
    print(f'{len(base)} vertices, {len(cycles)} 14-cycles: {minima} vs {maximum}.')
    if minima > maximum:
        return
    assert minima == maximum and all(len(c) == 2 for c in choices)

    # Across all cycles, tightness forces exactly 5 omitted u-edges on each.
    # With bit x_v selecting the second local choice, the contribution from
    # v to the count modulo two is x_v, 1+x_v, or zero.
    constant = 1 << len(base)
    equations = []
    for c in cycles:
        equation = constant
        for i,v in enumerate(c):
            off = next(w for w in base[v] if w not in (c[i-1], c[(i+1)%14]))
            if off in choices[v]:
                equation ^= 1 << v
                if off == choices[v][0]:
                    equation ^= constant
        equations.append(equation)
    pivots = {}
    for i, row in enumerate(equations):
        certificate = 1 << i
        while row & (constant-1):
            column = (row & -row).bit_length()-1
            if column not in pivots:
                pivots[column] = row, certificate
                break
            line, witness = pivots[column]
            row ^= line
            certificate ^= witness
        if row == constant:
            selected = [j for j in range(i+1) if certificate >> j & 1]
            check_row = 0
            for j in selected:
                check_row ^= equations[j]
            assert check_row == constant
            print('The following 0-based cycle equations sum to 0=1:', *selected)
            return
    raise ValueError('This base passed the parity test.')

def rank_of_shortest_cycles(base):
    """Switching fixes tree edge signs; use chord coordinates for cycle space."""
    todo = [0]
    seen = {0}
    tree = set()
    for v in todo:
        for w in base[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
                tree.add(tuple(sorted((v,w))))
    chords = {(v,w): 0 for v,ns in enumerate(base) for w in ns if v<w and (v,w) not in tree}
    chords = {edge: 1<<i for i,edge in enumerate(chords)}
    pivots = {}
    for c in short_cycles(base,13):
        assert len(c) == 13
        row = 0
        for i,v in enumerate(c):
            row ^= chords.get(tuple(sorted((v,c[i-1]))),0)
        while row:
            column = row.bit_length()-1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    print('13-cycles span:', len(pivots), 'of', len(chords), 'cycle-space dimensions.')
    assert len(pivots) == len(chords) == 137

if __name__ == '__main__':
    for order in [372,384]:
        check(read_graph6(Path(__file__).with_name(f'k3_g14_n{order}.g6')))
    source = read_graph6(Path(__file__).with_name('k3_g13_n272.g6'))
    rank_of_shortest_cycles(source)
    double = [sorted(2*w+1-i%2 for w in source[i//2]) for i in range(2*len(source))]
    check(double)
