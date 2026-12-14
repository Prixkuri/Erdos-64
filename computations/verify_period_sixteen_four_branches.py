"""Check the four hanging branches of the period-sixteen six-cycle."""

from collections import Counter
from itertools import combinations_with_replacement, product


POSITIONS = (1, 2, 1, 2)
SHORT_SETS = ((4,), (4, 5), (4, 6), (4, 5, 6))
POWERS = (4, 8, 16, 32)
ADJACENT = ((0, 1), (1, 0), (2, 3), (3, 2))


def is_power_cycle(length):
    return length >= 4 and length & (length - 1) == 0


def arc_lengths(i, j):
    if i // 2 == j // 2:
        distance = abs(POSITIONS[i] - POSITIONS[j])
    else:
        distance = POSITIONS[i] + POSITIONS[j]
    return distance, 6 - distance


def maximal_profiles():
    """All inclusion-maximal pairs of permitted residue sets at positions 1, 2."""
    profiles = set()
    for red in range(1 << 16):
        row = []
        for position in (1, 2):
            allowed = frozenset(
                r for r in range(16)
                if red & (1 << ((position - r) % 16))
                and not red & (1 << ((position + r) % 16))
            )
            row.append(allowed)
        if all(4 in allowed for allowed in row):
            profiles.add(tuple(row))
    maximal = [
        (left, right) for left, right in profiles
        if not any(
            (left, right) != other and left <= other[0] and right <= other[1]
            for other in profiles
        )
    ]
    return sorted(maximal, key=lambda row: tuple(tuple(sorted(s)) for s in row))


def short_sets_compatible(short):
    return all(
        not is_power_cycle(r + s + arc)
        for i in range(4) for j in range(i)
        for r in short[i] for s in short[j] for arc in arc_lengths(i, j)
    )


def possible_length(i, r, residues, short):
    """Necessary conditions for one actual length, including all fixed short routes."""
    if r < 2 or r % 16 not in residues[i]:
        return False
    if r in (5, 6) and r not in short[i]:
        return False
    return all(
        not is_power_cycle(r + s + arc)
        for j in range(4) if j != i
        for s in short[j] for arc in arc_lengths(i, j)
    )


def possible_single(i, q, residues, short):
    def can_hit(offset):
        return any(possible_length(i, p + q - offset, residues, short) for p in POWERS)

    return (
        can_hit(0)
        and can_hit(2)
        and (possible_length(i, q + 1, residues, short) or can_hit(1))
    )


def possible_pair(i, j, cuts, residues, short):
    # For powers >=16, a residue test already gives a sufficient overestimate.
    large_residues = {
        (r + s - cuts[i] - cuts[j]) % 16 for r in residues[i] for s in residues[j]
    }
    lengths = []
    for k in (i, j):
        lengths.append([
            r - cuts[k] for r in range(cuts[k] + 1, cuts[k] + 9)
            if possible_length(k, r, residues, short)
        ])
    small_sums = {a + b for a in lengths[0] for b in lengths[1]}
    return all(
        (-offset) % 16 in large_residues
        or 4 - offset in small_sums
        or 8 - offset in small_sums
        for offset in range(4)
    )


def possible_adjacent(i, j, residues, short):
    return any(
        possible_length(i, p - 1, residues, short)
        or possible_length(j, p - 2, residues, short)
        for p in POWERS
    )


def main():
    counts = Counter()
    profiles = maximal_profiles()
    for left, right in profiles:
        residues = (left, right, left, right)
        options = [[s for s in SHORT_SETS if set(s) <= row] for row in residues]
        for short in product(*options):
            if not short_sets_compatible(short):
                continue
            counts["short assignments"] += 1
            cut_options = [
                [q for q in range(3) if possible_single(i, q, residues, short)]
                for i in range(4)
            ]
            for cuts in product(*cut_options):
                counts["single-piece tests"] += 1
                if not all(
                    possible_pair(i, j, cuts, residues, short)
                    for i, j in combinations_with_replacement(range(4), 2)
                ):
                    continue
                counts["two-piece tests"] += 1
                print("before adjacent-edge test", sorted(left), sorted(right), short, cuts)
                if all(possible_adjacent(i, j, residues, short) for i, j in ADJACENT):
                    counts["adjacent-edge tests"] += 1
    print("maximal residue profiles", len(profiles))
    for stage in ("short assignments", "single-piece tests", "two-piece tests", "adjacent-edge tests"):
        print(stage, counts[stage])
    if counts["adjacent-edge tests"] != 0:
        raise SystemExit("A candidate survived the necessary conditions.")


if __name__ == "__main__":
    main()
