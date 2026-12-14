"""Finite checks for odd terminal cycles of a cactus with marked leaves and degree-two vertices."""
from verify_dec10_two_mark_unicycle import sites, valid, aligned

F_BAD = {1, 3, 7, 15, 31}
D_BAD = {2, 6, 14, 30}

def avoids(p, q, gap):
    return (not any(a + gap + b in F_BAD for a in p[0] for b in q[0]) and
            not any(a + gap + b in D_BAD for a in p[1] for b in q[1]))

def minimal(ps):
    return sorted((p for p in ps if not any(
        q != p and q[0] <= p[0] and q[1] <= p[1] for q in ps)),
        key=lambda p: (sorted(p[0]), sorted(p[1])))

def cycle_profiles(n):
    # Positions 1,...,n-1 lie on the arc avoiding the root 0.
    ws = [()]
    for j in range(1, n):
        ws = [w + (s,) for w in ws for s in sites
              if valid(w + (s,)) and all(
                  avoids(t[1:], s[1:], n - j + i) for i,t in enumerate(w, 1))]
    ps = {(frozenset(a + dist for i,(_,f,_) in enumerate(w,1)
                     for dist in (i,n-i) for a in f),
           frozenset(a + dist for i,(_,_,d) in enumerate(w,1)
                     for dist in (i,n-i) for a in d)) for w in ws}
    mins = minimal(ps)
    print("n, words, distinct profiles, minimal:", n, len(ws), len(ps), len(mins), flush=True)
    return mins

def side_profiles(length):
    words = [()]
    for _ in range(length):
        words = [w+(s,) for w in words for s in sites if
                 valid(w+(s,)) and aligned(w+(s,))]
    parts = [set(), set()]
    for w in words:
        if not valid(w) or not aligned(w):
            continue
        f = frozenset(i+a for i,(_,row,_) in enumerate(w,1) for a in row)
        d = frozenset(i+a for i,(_,_,row) in enumerate(w,1) for a in row)
        parity = {a % 2 for a in f}
        assert len(parity) == 1
        parts[parity.pop()].add((f,d))
    e,o = map(minimal, parts)
    if length != 4:
        return e,o
    combinations = sum(avoids(p,q,0) for p in e for q in o)
    print("even, odd, compatible four-position profiles:",len(e),len(o),combinations)
    assert (len(e),len(o),combinations) == (17,22,0)
    return e,o

def check_corridor(p, profiles):
    # w records all ordinary sites between the two distinguished roots.
    assert not any(avoids(p,q,0) for q in profiles)
    wlist = [()]
    counts = []
    external = {p}
    for gap in range(1,5):
        for w in wlist:
            external.add(tuple(frozenset([a+gap for a in p[k]] +
                [a+gap-i for i,s in enumerate(w,1) for a in s[k+1]]) for k in (0,1)))
        assert not any(avoids(p,q,gap) and
                       all(avoids(s[1:],q,gap-i) for i,s in enumerate(w,1))
                       for w in wlist for q in profiles)
        wlist = [w + (s,) for w in wlist for s in sites if
                 avoids(p,s[1:],gap) and valid(w + (s,))]
        counts.append(len(wlist))
    print("F,D,continuations:", sorted(p[0]),sorted(p[1]),counts)
    assert not wlist
    return external

if __name__ == "__main__":
    profiles = cycle_profiles(3) + cycle_profiles(5)
    assert not cycle_profiles(7)
    side_profiles(4)
    exterior = minimal(set.union(*(check_corridor(p,profiles) for p in profiles)))
    assert len(exterior) == 10
    for n,expected in ((6,6),(10,11),(12,15),(14,11)):
        mins = cycle_profiles(n)
        assert len(mins) == expected and not any(avoids(a,p,0) for a in exterior for p in mins)
    for ps in side_profiles(8):
        alive = sum(avoids(a,p,0) and avoids(a,q,0) and avoids(p,q,0)
                    for a in exterior for p in ps for q in ps)
        print("same-parity eight-site profiles, viable triples:",len(ps),alive)
        assert alive == 0
