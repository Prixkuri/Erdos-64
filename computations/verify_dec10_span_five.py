"""Check the block-count inequality for chords of span five."""
from check_dec10_all_span_cases import trans


def check(r):
    edges = trans(5, r)
    h = dict.fromkeys({x for u, v, _ in edges for x in (u, v)}, 0)
    def weight(v, w):
        return 6*w - 3 - 6*int(v.endswith('+-+00-'))
    for _ in range(len(h) + 1):
        modified = False
        for u, v, w in edges:
            d = h[u] + weight(v, w)
            if h[v] < d:
                h[v] = d
                modified = True
        if not modified:
            break
    assert all(h[v] - h[u] >= weight(v, w) for u, v, w in edges)
    return len(edges), max(h.values(), default=0)


if __name__ == '__main__':
    print([check(r) for r in range(10)])
