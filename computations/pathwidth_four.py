"""Exact reachability for pathwidth four, with optional search limits and dominance.

Uses the path-forest labels of treewidth_three.Bag. Bit k in field i means that
forest shape i can be realized using k edges. All local updates are transfers
from a single old field with a constant length shift.
"""
from argparse import ArgumentParser
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from time import monotonic
import json

from treewidth_three import Bag, normalize, trace


def subsets(items):
    return (chosen for r in range(len(items)+1) for chosen in combinations(items,r))


def shifted(bits, amount):
    return bits << amount if amount >= 0 else bits >> -amount


class Transfers:
    def __init__(self, targets, fixed_pair=False):
        self.fixed_pair=fixed_pair
        small, large = Bag(4), Bag(5)
        width=max(targets)
        field=(1<<width)-1
        banned=sum(1<<q for q in targets)
        self.start=1<<(width*small.index[()])
        self.shape_count=len(small.shapes)
        self.big_shape_count=len(large.shapes)
        self.moves=[]
        self.finish=[]

        def compile_plan(edges, forget):
            # Each possible new cycle uses a subset of these local edges. Its
            # old portion is one of the stored path forests, possibly empty.
            joins=defaultdict(int)
            reject=0
            survivors=tuple(v for v in range(5) if v!=forget)
            renumber={v:i for i,v in enumerate(survivors)}
            for local in subsets(edges):
                shift=len(local)
                for source,shape in enumerate(small.shapes):
                    old=[e for p in shape for e in zip(p,p[1:])]
                    joined=trace(old+list(local))
                    if joined=='cycle':
                        reject |= ((banned>>shift)&field)<<(width*source)
                    elif joined is not None and forget is not None:
                        if any(forget in (p[0],p[-1]) for p in joined):continue
                        # Validate each forest against the shared five-label grammar.
                        assert joined in large.index
                        dropped=normalize(tuple(tuple(renumber[v] for v in p if v!=forget) for p in joined))
                        dest=small.index[dropped]
                        offset=width*(dest-source)+shift
                        joins[offset]|=(field>>shift)<<(width*source)
            return reject,tuple(joins.items())

        for z in range(2 if fixed_pair else 0,5):
            others=tuple(v for v in range(5) if v!=z)
            for ends in subsets(others):
                edges=tuple((z,w) for w in ends)
                added=tuple(sum(v in e for e in edges) for v in range(5))
                reject,plan=compile_plan(edges,z)
                self.moves.append((z,ends,others,added,reject,plan))
        for edges in subsets(tuple(combinations(range(4),2))):
            added=tuple(sum(v in e for e in edges) for v in range(4))
            reject,_=compile_plan(edges,None)
            self.finish.append((added,reject,edges))

        self.perms=[]
        for perm,mapping in small.relabels:
            if fixed_pair and max(perm[:2])!=1:continue
            mask_by_shift=defaultdict(int)
            # Bag.variants puts the old field mapping[i] in new field i.
            for dest,source in enumerate(mapping):
                mask_by_shift[width*(dest-source)] |= field<<(width*source)
            self.perms.append((perm,tuple(mask_by_shift.items())))

    @staticmethod
    def apply(bits,plan):
        out=0
        for delta,mask in plan:
            out |= shifted(bits&mask,delta)
        return out

    @lru_cache(maxsize=None)
    def orders(self, degrees):
        sorted_degrees=tuple(sorted(degrees[:2])+sorted(degrees[2:]) if self.fixed_pair else sorted(degrees))
        return sorted_degrees,[(p,plan) for p,plan in self.perms if tuple(degrees[i] for i in p)==sorted_degrees]

    def canonical(self,degrees,bits):
        degrees,orders=self.orders(degrees)
        best,which=min((self.apply(bits,plan),p) for p,plan in orders)
        return degrees,best,which

    @lru_cache(maxsize=None)
    def legal(self,degrees,cubic):
        final=[(bad,edges) for added,bad,edges in self.finish
               if all(a+b>=3 and (not cubic or a+b==3) for a,b in zip(added,degrees))]
        ways=[]
        for z,ends,remaining,added,bad,plan in self.moves:
            summed=tuple(a+b for a,b in zip(degrees+(0,),added))
            if summed[z]<3 or (cubic and max(summed)>3): continue
            d=tuple(min(3,summed[v]) for v in remaining)
            ways.append((z,ends,d,bad,plan))
        return final,ways


def recover(records,identifier,final_edges):
    moves=[]
    while identifier:
        identifier,step=records[identifier]
        moves.append(step)
    boundary=list(range(4));edges=[];next_vertex=4
    for z,ends,perm in reversed(moves):
        current=boundary+[next_vertex]; next_vertex+=1
        edges.extend((current[z],current[w]) for w in ends)
        kept=current[:z]+current[z+1:]
        boundary=[kept[i] for i in perm]
    edges.extend((boundary[u],boundary[v]) for u,v in final_edges)
    return next_vertex,edges


def decide(targets,limit,seconds,cubic,dominance,witness=None,fixed_pair=False):
    templates=Transfers(targets,fixed_pair)
    start=(0,0,0,0),templates.start
    queue=deque([(start,0,4)])
    live={start:0}
    records=[None]
    groups=defaultdict(lambda:defaultdict(set))
    groups[start[0]][start[1].bit_count()].add(start[1])
    checked=dominated=0
    start_time=monotonic();depth_so_far=3
    print('targets',sorted(targets),'forest shapes',templates.shape_count,templates.big_shape_count,
          'cubic only',cubic,'dominance',dominance,flush=True)
    while queue:
        state,idx,depth=queue.popleft()
        if live.get(state)!=idx:continue
        if checked>=limit or monotonic()-start_time>=seconds:
            print('UNDECIDED','processed',checked,'live',len(live),'accepted into queue',len(records),
                  'pending',len(queue)+1,'current order',depth,flush=True)
            return 'UNDECIDED'
        if depth>depth_so_far:
            depth_so_far=depth
            print('order',depth,'processed',checked,'live',len(live),'queued',len(records),flush=True)
        checked+=1
        degrees,bits=state
        final,ways=templates.legal(degrees,cubic)
        for bad,edges in final:
            if not bits&bad:
                n,found=recover(records,idx,edges)
                if witness: Path(witness).write_text(json.dumps({'n':n,'edges':found,'targets':sorted(targets)}))
                print('ACCEPT','order',n,'edge count',len(found),'processed',checked,flush=True)
                return 'ACCEPT'
        for z,ends,d,bad,plan in ways:
            if bits&bad: continue
            d,nb,perm=templates.canonical(d,templates.apply(bits,plan))
            key=d,nb
            if key in live:continue
            weight=nb.bit_count();group=groups[d]
            if dominance:
                if any((other&nb)==other for w,values in group.items() if w<weight for other in values):
                    dominated+=1;continue
                for w,values in group.items():
                    if w<=weight:continue
                    remove=[other for other in values if (other&nb)==nb]
                    for other in remove:
                        values.remove(other);del live[d,other]
            ni=len(records);records.append((idx,(z,ends,perm)))
            live[key]=ni;group[weight].add(nb);queue.append((key,ni,depth+1))
    print('EMPTY','processed',checked,'live',len(live),'queued',len(records),
          'dominated candidates',dominated,'last order processed',depth_so_far,flush=True)
    return 'EMPTY'


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('powers',type=int,nargs='*',default=[4,8,16])
    cli.add_argument('--limit',type=int,default=100000)
    cli.add_argument('--seconds',type=float,default=120)
    cli.add_argument('--cubic',action='store_true')
    cli.add_argument('--no-dominance',action='store_true')
    cli.add_argument('--witness')
    cli.add_argument('--fixed-pair',action='store_true',help='keep two distinguished vertices in every bag')
    p=cli.parse_args()
    if any(n<4 or n&(n-1) for n in p.powers):cli.error('powers must be at least four')
    decide(set(p.powers),p.limit,p.seconds,p.cubic,not p.no_dominance,p.witness,p.fixed_pair)
