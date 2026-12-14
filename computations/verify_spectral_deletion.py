"""Verify the integer inequalities in ../docs/notes/spectral-deletion.zh.md for 2048 vertices."""

def trace_bound_positive(vertices, cubic_vertices):
    length = 32
    denominator = 2 * vertices + cubic_vertices
    numerator = 3 * cubic_vertices
    error_bound = 2 * vertices + 2 * (2 ** (length // 2) - 1) * cubic_vertices
    # Raise the inequality to its positive denominator, avoiding logarithms.
    return (1 << (length * numerator)) > error_bound ** denominator


def verify(label, last, removed_vertices, loss_of_cubic_vertices):
    for removed in range(last + 2):
        vertices = 2048 - removed_vertices * removed
        cubic_vertices = 2048 - loss_of_cubic_vertices * removed
        passed = trace_bound_positive(vertices, cubic_vertices)
        if passed != (removed <= last):
            raise ValueError(f"unexpected result for {label}, {removed=}")
    print(f"{label}: every value from 0 to {last} passes; {last + 1} fails the bound")


if __name__ == "__main__":
    verify("removed edges", 193, 0, 2)
    verify("removed vertices", 123, 1, 4)
    verify("vertices on disjoint cycles", 342, 1, 2)
