"""Independently maximize the number of five-step chords with no dyadic cycle."""
import sys


def threshold(n):
    p = 1 << (n.bit_length() - 1)
    if n == p:
        return 0
    if n % 4 == 0:
        return (n - p)//2 - 1
    if n == p + 2:
        return n//4
    return max(n//6 + 1, (n - p)//2)


def maximum(n):
    assert n >= 10 and n % 2 == 0
    if n & (n-1) == 0:
        return -1  # Even the empty matching has a dyadic cycle.
    g = [{(i-1)%n,(i+1)%n} for i in range(n)]
    limit = (1 << (n.bit_length()-1)) - 1
    def creates_cycle(a,b):
        def path(v,d,seen):
            if v == b:
                return d >= 3 and d & (d+1) == 0
            return d < limit and any(path(w,d+1,seen|{w}) for w in g[v]-seen)
        return path(a,0,{a})
    edges = sorted({tuple(sorted((i,(i+5)%n))) for i in range(n)})
    best = 0
    def visit(pos,free,count):
        nonlocal best
        best = max(best,count)
        if count + min(len(free)//2,len(edges)-pos) <= best:
            return
        a,b = edges[pos]
        if a in free and b in free and not creates_cycle(a,b):
            g[a].add(b); g[b].add(a)
            visit(pos+1,free-{a,b},count+1)
            g[a].remove(b); g[b].remove(a)
        visit(pos+1,free,count)
    visit(0,set(range(n)),0)
    return best


if __name__ == '__main__':
    for n in range(10,int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 31,2):
        result = maximum(n) + 1
        assert result == threshold(n), (n,result,threshold(n))
        print(n,result,flush=True)
