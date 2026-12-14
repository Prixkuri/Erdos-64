"""Independent width-four reachability check by searching actual partial graphs.

No shared transition compiler, graph library, dominance or external solver.
The representative of each signature is a concrete graph with four active vertices.
"""
import argparse
from collections import deque
from itertools import combinations, permutations


def subsets(seq):
    return [s for k in range(len(seq)+1) for s in combinations(seq,k)]


def standard(paths):
    return tuple(sorted(min(p,p[::-1]) for p in paths))


def add_edges(adj,edges):
    adj=adj.copy()
    for u,v in edges:
        assert u!=v and not (adj[u]>>v&1)
        adj[u]|=1<<v;adj[v]|=1<<u
    return adj


def bad_through(adj,root,banned):
    limit=max(banned)
    def visit(v,used,length):
        if length in banned and adj[v]>>root&1:return True
        if length>=limit:return False
        todo=adj[v]&~used
        while todo:
            w=todo&-todo;todo-=w
            if visit(w.bit_length()-1,used|w,length+1):return True
        return False
    return visit(root,1<<root,1)


def run(targets,fixed_pair=False):
    limit=max(targets)
    labels=range(4)
    shapes={standard((p,)) for k in (2,3,4) for p in permutations(labels,k)}
    shapes.update(standard((p[:2],p[2:])) for p in permutations(labels))
    shapes=sorted(shapes);index={s:i for i,s in enumerate(shapes)}
    renames=[]
    for perm in permutations(labels):
        if fixed_pair and set(perm[:2])!={0,1}:continue
        renames.append((perm,[index[standard(tuple(tuple(perm[x] for x in p) for p in sh))] for sh in shapes]))

    def signature(adj,boundary):
        order={v:i for i,v in enumerate(boundary)}
        bits=[0]*len(shapes);pairs={pair:[] for pair in combinations(labels,2)}
        for a,root in enumerate(boundary):
            def visit(v,used,length,through):
                if v in order and length:
                    through=through+(order[v],)
                    if order[v]>a:
                        bits[index[(through,)]]|=1<<length
                        if len(through)==2:pairs[through].append((used,length))
                if length+1==limit:return
                todo=adj[v]&~used
                while todo:
                    w=todo&-todo;todo-=w
                    visit(w.bit_length()-1,used|w,length+1,through)
            visit(root,1<<root,0,(a,))
        for (p,paths1),(q,paths2) in combinations(pairs.items(),2):
            if set(p)&set(q):continue
            total=0
            for used,l1 in paths1:
                for seen,l2 in paths2:
                    if l1+l2<limit and not used&seen:total|=1<<(l1+l2)
            bits[index[standard((p,q))]]=total
        degree=tuple(min(3,adj[v].bit_count()) for v in boundary)
        sd=tuple(sorted(degree[:2])+sorted(degree[2:]) if fixed_pair else sorted(degree))
        return sd,min(tuple(bits[i] for i in mapping) for p,mapping in renames if tuple(degree[i] for i in p)==sd)

    adj=[0]*4;boundary=tuple(labels)
    todo=deque([(adj,boundary)])
    seen={signature(adj,boundary)}
    max_order=4;steps=0;valid=0
    while todo:
        adj,boundary=todo.popleft();steps+=1
        max_order=max(max_order,len(adj))
        for edges in subsets(tuple(combinations(boundary,2))):
            if any(adj[v].bit_count()+sum(v in e for e in edges)<3 for v in boundary):continue
            full=add_edges(adj,edges)
            if not any(bad_through(full,v,targets) for v in boundary):
                print('ACCEPT',len(adj),steps);return
        fresh=adj+[0];live=boundary+(len(adj),)
        for z in live[2:] if fixed_pair else live:
            kept=tuple(v for v in live if v!=z)
            for ends in subsets(kept):
                if len(ends)+fresh[z].bit_count()<3:continue
                updated=add_edges(fresh,[(z,w) for w in ends]);
                if bad_through(updated,z,targets):continue
                valid+=1
                key=signature(updated,kept)
                if key not in seen:
                    seen.add(key);todo.append((updated,kept))
    print('EMPTY',sorted(targets),'representatives',steps,'valid labeled moves',valid,'last first-reached order',max_order)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('powers',type=int,nargs='*',default=[4,8,16])
    parser.add_argument('--fixed-pair',action='store_true',help='keep two distinguished vertices in every bag')
    args=parser.parse_args()
    run(set(args.powers),args.fixed_pair)
