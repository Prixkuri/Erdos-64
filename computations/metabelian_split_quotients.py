"""Check abelian quotients of the two-layer graph with one crossing matching."""

from functools import cache
from metabelian_haar_quotients import echelon, generic_motifs, main, normal


def odd_basis(rows):
    basis = echelon(rows)
    while True:
        options = list(basis)
        if len(basis) == 2:
            options.append(tuple(a+b for a, b in zip(*basis)))
        even = next((v for v in options if all(x % 2 == 0 for x in v)), None)
        if even is None:
            return basis
        basis = echelon((*basis, tuple(x//2 for x in even)))


def find_split(basis):
    directions = ((1, 0), (0, 1))
    if any(normal(v, basis) == (0, 0) for v in directions):
        return 'identity', ()
    if any(normal((2*x, 2*y), basis) == (0, 0) for x, y in directions):
        return 'involution', ()

    @cache
    def neighbors(vertex):
        x, y, side = vertex
        a, b = directions[side]
        return [(*normal((x+t*a, y+t*b), basis), side) for t in (1, -1)] + [(x, y, 1-side)]

    n = basis[0][0]*basis[1][1] if len(basis) == 2 else 0
    if n == 3:
        return 'prism', {(i,j,s) for i in range(basis[0][0])
                         for j in range(basis[1][1]) for s in (0,1)}
    for side, (a,b) in enumerate(directions):
        c,d = directions[1-side]
        for slope, width in ((2,6),(3,9)):
            if not any(normal((c-t*slope*a,d-t*slope*b),basis)==(0,0) for t in (-1,1)):
                continue
            rows=[[(*normal((i*a,i*b),basis),s) for i in range(width)] for s in (side,1-side)]
            points=set().union(*rows)
            if len(points) == 2 * width:
                assert all(rows[1][i] in neighbors(rows[0][i]) for i in range(width))
                assert all(v in neighbors(u) for row, step in zip(rows,(1,slope))
                           for u,v in zip(row,row[step:]))
                return f'splitstrip{slope}',points

    for side, (a, b) in enumerate(directions):
        if normal((3*a,3*b), basis) != (0, 0):
            continue
        c, d = directions[1-side]
        columns = [[(*normal((i*c+j*a,i*d+j*b), basis), s)
                    for s in (side,1-side) for j in range(3)] for i in range(3)]
        vertices = set().union(*columns)
        if len(vertices) == 18:
            assert all(col[(j+1)%3] in neighbors(col[j]) and col[3+j] in neighbors(col[j])
                       for col in columns for j in range(3))
            assert all(columns[i+1][3+j] in neighbors(columns[i][3+j]) for i in (0,1) for j in range(3))
            return 'threetriangles', vertices

    return generic_motifs(basis, neighbors, ('00020021','12002000','20200202'))


if __name__ == '__main__':
    main(find_split, odd_basis)
