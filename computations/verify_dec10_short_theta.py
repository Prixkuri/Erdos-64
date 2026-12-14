from functools import lru_cache
from itertools import product
from verify_dec10_terminal_odd_cactus import sites,valid,aligned,minimal
from verify_dec10_theta_pole_windows import depths
Z=(frozenset(),frozenset())
def unite(p,q):return tuple(a|b for a,b in zip(p,q))
def plus(p,q):return tuple(frozenset(k+q for k in a) for a in p)
@lru_cache(None)
def ok(p,q,g):return not any(a+b+g in bad for x,y,bad in zip(p,q,({1,3,7,15,31,63},{2,6,14,30,62}))for a in x for b in y)
S=[(s[0],frozenset(s[1]),frozenset(s[2]))for s in sites]
@lru_cache(None)
def words(n,mono=False):
 if not n:return [()]
 return [w+(s,)for w in words(n-1,mono)for s in S if valid(w+(s,))and(not mono or aligned(w+(s,)))]
def pp(w):return tuple(frozenset(i+k for i,s in enumerate(w,1)for k in s[j])for j in (1,2))
@lru_cache(None)
def arms(L):return minimal({pp(w) for w in words(L,True)})
@lru_cache(None)
def middle(a,b):
 # a,b are lengths of two fully present arms. Ignore the third arm's middle.
 ans=set()
 for x,y in product(words(a-1),words(b-1)):
  ax=list(enumerate(x,1));by=list(enumerate(y,1))
  if any(not ok(s[1:],t[1:],min(i+j,a-i+b-j)) or not ok(s[1:],t[1:],max(i+j,a-i+b-j)) for i,s in ax for j,t in by):continue
  if any(not ok(s[1:],t[1:],a+b-(j-i)) for w in (ax,by)for i,s in w for j,t in w if i<j):continue
  u=v=Z
  for length,other,row in [(a,b,ax),(b,a,by)]:
   for i,s in row:
    u=unite(u,unite(plus(s[1:],i),plus(s[1:],other+length-i)))
    v=unite(v,unite(plus(s[1:],length-i),plus(s[1:],other+i)))
  ans.add((u,v))
 return ans
def check(a,b,L):
 if (a+b)&(a+b-1)==0:return set()
 ps=arms(L)
 res=set()
 for u,v in middle(a,b):
  for p in ps:
   if not ok(p,u,0):continue
   for q in ps:
    if not ok(q,v,0) or not ok(p,q,a) or not ok(p,q,b):continue
    h=next(iter(p[0]))%2;g=next(iter(q[0]))%2
    c=(h+g)%2
    f=all(k%2==h for k in u[0]) and all(k%2==g for k in v[0])
    res.add((c, f and a%2==b%2==c))
 return res
if __name__=='__main__':
 for a in range(1,4):
  for b in range(max(2,a),9):
   print(a,b,check(a,b,4),flush=True)

def finite(a,b,c):
 from itertools import combinations
 lengths=(a,b,c)
 if any((u+v)&(u+v-1)==0 for u,v in combinations(lengths,2)):return "power"
 adj=[[],[]]; info={}
 def edge(v,w):adj[v].append(w);adj[w].append(v)
 for j,l in enumerate(lengths):
  last=0
  for d in range(1,l):
   v=len(adj);info[v]=d;adj.append([]);edge(v,last);last=v
  edge(last,1)
 n=len(adj);slots=list(info)
 paths=[]
 def extend(path):
  if len(path)>1 and path[-1] in info and path[-1]>path[0]:paths.append(tuple(path))
  for v in adj[path[-1]]:
   if v not in path:extend(path+[v])
 for v in slots:extend([v])
 pairs={}
 for path in paths:pairs.setdefault((path[0],path[-1]),set()).add(len(path)-1)
 menus={}
 for (v,w),ds in pairs.items():
  for y,s in enumerate(S):
   m=sum(1<<i for i,t in enumerate(S) if all(ok(s[1:],t[1:],d)for d in ds))
   menus[v,w,y]=m;menus[w,v,y]=m
 ends=sum(1<<i for i,s in enumerate(S) if s[0] in "OT")
 even=sum(1<<i for i,s in enumerate(S) if s[0] in "SOT")
 odd=sum(1<<i for i,s in enumerate(S) if s[0] in "TE")
 cuts=[]
 for path in paths:
  if len(path)<3 or len(path)%2==0:continue
  if any(k%2 for k,v in enumerate(path) if v not in info):continue
  cuts.append([(v,ends if j in (0,len(path)-1) else odd if j%2 else even) for j,v in enumerate(path)if v in info])
 def sol(dom,rem):
  if any(all(dom[v]&~m==0 for v,m in path)for path in cuts):return False
  if not rem:return True
  v=min(rem,key=lambda t:dom[t].bit_count());rem=rem-{v}
  for y in range(len(S)):
   bit=1<<y
   if not dom[v]&bit:continue
   nd=dom.copy();nd[v]=bit
   for w in rem:
    nd[w]&=menus[v,w,y]
    if not nd[w]:break
   else:
    if sol(nd,rem):return True
  return False
 if len({l%2 for l in lengths})==2:return 'non-bipartite surviving' if sol(dict.fromkeys(slots,511),set(slots)) else 'closed'
 color={(v,k):sum(1<<i for i,s in enumerate(S) if any((info[v]+z)%2==k for z in s[1])) for v in slots for k in range(2)}
 for v in slots:
  for w in slots:
   if v==w:continue
   ds=dict.fromkeys(slots,511);ds[v]=color[v,0];ds[w]=color[w,1]
   if sol(ds,set(slots)):return 'mixed surviving'
 return 'aligned'
if __name__=='__main__':
 for a in range(1,4):
  for b in range(max(a,2),9):
   print('small',a,b,[(c,finite(a,b,c))for c in range(b,9)],flush=True)
def four_rays(a):
 # Four length-four segments: two leave each of the two poles.
 P=arms(4);groups={}
 for p,q in product(P,repeat=2):
  if ok(p,q,0):
   u=unite(p,q);g=frozenset(x%2 for x in u[0]);groups.setdefault(g,set()).add(u)
 groups={g:minimal(ps)for g,ps in groups.items()}
 counts=[0,0]
 for w in words(a-1):
  marks={((i+x)%2) for i,s in enumerate(w,1) for x in s[1]}
  for g,ps in groups.items():
   for h,qs in groups.items():
    mixed=len(g|{(a+x)%2 for x in h}|marks)!=1
    for p in ps:
     if not all(ok(p,s[1:],i) for i,s in enumerate(w,1)):continue
     for q in qs:
      if all(ok(q,s[1:],a-i)for i,s in enumerate(w,1)) and ok(p,q,a):counts[mixed]+=1
 return counts

if __name__=='__main__':
 for a in range(1,4):
  res=four_rays(a);print("four rays",a,res);assert res[1]==0
  for b in range(max(2,a),9):
   assert all(z[1] for z in check(a,b,4))
   for c in range(b,9):assert finite(a,b,c) in ('closed','aligned','power')
