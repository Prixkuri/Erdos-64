"""Check the three-length leaf-block alternatives by finite binary automata."""

from collections import deque
from itertools import combinations, product


digits = tuple(product(range(2), repeat=3))
forms = []
positive_clauses = []


def atom(coefficients, constant, min_bit):
    # min_bit = None tests equality to zero. Otherwise test a power >= 2**min_bit.
    form = (tuple(coefficients), constant, min_bit)
    if form not in forms:
        forms.append(form)
    return forms.index(form)


units = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
positive_clauses.append([atom(units[0], 0, 2)])  # x is a power >= 4
positive_clauses.append([atom(units[1], 1, 1)])  # y + 1 is a power >= 2
close = []
for a, b in combinations(units, 2):
    difference = tuple(left - right for left, right in zip(a, b))
    close.extend(atom(difference, step, None) for step in (-2, -1, 1, 2))
positive_clauses.append(close)
for copies, shifts in ((2, (0, 1, 2, 4)), (3, (0, 1, 2, 3))):
    for shift in shifts:
        clause = []
        for i in range(copies + 1):
            for j in range(copies + 1 - i):
                clause.append(atom((i, j, copies - i - j), shift, 2))
        positive_clauses.append(clause)

forbidden = [atom(unit, 2, 2) for unit in units]  # no rooted cycle is a power
forbidden.extend(atom(unit, 0, None) for unit in units)  # all lengths are positive
for a, b in combinations(units, 2):
    forbidden.append(atom(tuple(i - j for i, j in zip(a, b)), 0, None))

# The surviving unordered set is {1,3,4}. Exclude it in every ordering.
exceptional = [
    [atom(unit, -k, None) for k in (1, 3, 4)] for unit in units
]


def advance(state, position, contribution, min_bit):
    if state is None:
        return None
    carry, seen = state
    carry, bit = divmod(carry + contribution, 2)
    if bit and (min_bit is None or position < min_bit or seen):
        return None
    return carry, seen or bool(bit)


def finish(state, position, min_bit):
    if state is None:
        return False
    carry, seen = state
    if min_bit is None:
        return carry == 0
    # All power forms have nonnegative coefficients and constants.
    if seen:
        return carry == 0
    return (
        carry > 0 and carry.bit_count() == 1
        and position + carry.bit_length() - 1 >= min_bit
    )


def accepted(values):
    return (
        all(any(values[i] for i in clause) for clause in positive_clauses)
        and not any(values[i] for i in forbidden)
        and not all(any(values[i] for i in row) for row in exceptional)
    )


def check():
    initial = (0, tuple((constant, False) for _, constant, _ in forms))
    seen = {initial}
    pending = deque([initial])
    additions = [
        tuple(sum(a * b for a, b in zip(coef, bits)) for coef, _, _ in forms)
        for bits in digits
    ]
    min_bits = [min_bit for _, _, min_bit in forms]
    while pending:
        position, states = pending.popleft()
        values = [finish(s, position, k) for s, k in zip(states, min_bits)]
        if accepted(values):
            raise AssertionError("a nonexceptional spectrum is accepted")
        for column in additions:
            next_states = tuple(
                advance(s, position, add, k)
                for s, add, k in zip(states, column, min_bits)
            )
            if any(all(next_states[i] is None for i in clause)
                   for clause in positive_clauses):
                continue
            successor = (min(position + 1, 2), next_states)
            if successor not in seen:
                seen.add(successor)
                pending.append(successor)
    return len(seen)


if __name__ == "__main__":
    print(f"No spectrum outside {{1, 3, 4}}. Reachable live states: {check()}.")
