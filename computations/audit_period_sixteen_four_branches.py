"""Independent SAT audit of the four hanging branches. Requires z3-solver."""

from itertools import combinations, combinations_with_replacement, product

from z3 import And, Bool, Implies, Not, Or, Solver, sat, unsat


def audit():
    # Positions on a left-to-right transit and around the actual six-cycle.
    transit = (1, 2, 1, 2)
    circle = (1, 2, 5, 4)
    points = range(4)
    residues = range(16)
    short = range(2, 13)
    leaves = range(3)
    solver = Solver()
    mod = [[Bool(f"res_{i}_{a}") for a in residues] for i in points]
    length = [{r: Bool(f"len_{i}_{r}") for r in short} for i in points]
    trim = [[Bool(f"trim_{i}_{q}") for q in leaves] for i in points]

    for i in points:
        solver.add(length[i][4], Not(length[i][2]), Or(trim[i]))
        for a, b in combinations(leaves, 2):
            solver.add(Not(And(trim[i][a], trim[i][b])))
        for r in short:
            solver.add(Implies(length[i][r], mod[i][r % 16]))

    # Both orders of the two endpoints are available on different periods.
    for i, j in product(points, repeat=2):
        for a in residues:
            b = (transit[i] - transit[j] - a) % 16
            solver.add(Not(And(mod[i][a], mod[j][b])))

    for i, j in combinations(points, 2):
        arc = abs(circle[i] - circle[j])
        for r, s in product(short, repeat=2):
            totals = (r + s + arc, r + s + 6 - arc)
            if any(t & (t - 1) == 0 for t in totals):
                solver.add(Not(And(length[i][r], length[j][s])))

    def single(i, offset):
        # Necessary for some actual r with r + offset = a power >= 4.
        little = [length[i][p - offset] for p in (4, 8) if p - offset in short]
        return Or(mod[i][-offset % 16], *little)

    def pair(i, j, offset):
        # For powers >= 16 keep only congruence, even in a single branch type.
        terms = [And(mod[i][a], mod[j][(-offset - a) % 16]) for a in residues]
        terms.extend(And(length[i][r], length[j][s]) for r, s in product(short, repeat=2)
                     if r + s + offset in (4, 8))
        return Or(terms)

    for i, q in product(points, leaves):
        already_adjacent = length[i].get(q + 1, False)
        solver.add(Implies(trim[i][q], And(single(i, -q),
                                            Or(already_adjacent, single(i, 1 - q)),
                                            single(i, 2 - q))))

    for i, j in combinations_with_replacement(points, 2):
        needed = {k: pair(i, j, k) for k in range(-4, 4)}
        for a, b in product(leaves, repeat=2):
            solver.add(Implies(And(trim[i][a], trim[j][b]),
                               And([needed[k - a - b] for k in range(4)])))

    first = solver.check()
    print("Single and double closures:", first)
    assert first == sat
    for i, j in ((0, 1), (1, 0), (2, 3), (3, 2)):
        solver.add(Or(single(i, 1), single(j, 2)))
    final = solver.check()
    print("Including the edge between adjacent branches:", final)
    assert final == unsat


if __name__ == "__main__":
    audit()
