"""Finite path and cycle tables for ../docs/notes/eg64-dec10-two-mark-unicycle.en.md."""

# letter, depths of F, depths of D (only lower bounds for the two deep types)
sites = (
    ("S", {0}, set()), ("T", set(), {0}),
    ("O", {2}, {1, 2}), ("O", {2, 4}, {2, 3, 4}), ("O", {2, 4, 6}, set()),
    ("E", {1}, {1}), ("E", {1, 3}, {2, 3}),
    ("E", {1, 3, 5}, {3, 4, 5}), ("E", {1, 3, 5, 7}, set()),
)


def valid(w):
    """Test all subpaths in a linear word, including the word itself."""
    for i, (t, f, d) in enumerate(w):
        for j in range(i + 1, len(w)):
            u, h, e = w[j]
            gap = j - i
            if any(a + gap + b in (1, 3, 7) for a in f for b in h):
                return False
            if any(a + gap + b in (2, 6) for a in d for b in e):
                return False
            if not gap % 2 and t in "OT" and u in "OT":
                if all(v == "T" or (v == "E") == bool(k % 2)
                       for k, (v, _, _) in enumerate(w[i:j + 1])):
                    return False
    return True


def aligned(w):
    return len({(i + (t == "E")) % 2 for i, (t, _, _) in enumerate(w)
                if t not in ("T", "X")}) <= 1


if __name__ == "__main__":
    words = [()]
    for n in range(1, 8):
        words = [w + (s,) for w in words for s in sites if valid(w + (s,))]
        bad = sum(not aligned(w) for w in words)
        print(f"path {n}: {len(words)} admissible, {bad} mixed")
        if n == 7:
            assert bad == 0
        if n in (3, 5, 6):
            cyclic = [w for w in words
                      if all(valid(w[i:] + w[:i]) for i in range(n))]
            assert all(n % 2 == 0 and aligned(w) for w in cyclic)
            print(f"cycle {n}: {len(cyclic)} admissible")
