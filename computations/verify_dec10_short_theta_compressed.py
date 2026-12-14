"""Check the nine guaranteed D-depth records on all odd rank-two theta cores."""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
PURE=[({0},{0}),({1},{0,1}),({0,2},{1,2}),({1,3},{1,2,3}),({0,2,4},{2,3,4}),({0,2,4,6},set()),({1,3,5},set())]
S=[{0},{1}]+[{2+2*x for x in f}|{3+2*x for x in d}for f,d in PURE]
D={2**j-2 for j in range(2,10)}
@lru_cache(None)
def ok(x,y,gaps,ignore_marks):
 return ignore_marks or all(not any(a+b+d in D for a in S[x] for b in S[y]) for d in gaps)
def power_pair(ls):return any((u+v)&(u+v-1)==0 for u,v in combinations(ls,2) if u and v)
def solve(a,b,c,ignore_marks=False):
 if power_pair((a,b,c)):return False
 adj=[[],[]];sites=[]
 def link(v,w):adj[v].append(w);adj[w].append(v)
 def addpath(root,other,length,off):
  v=root
  for i in range(1,length+1):
   if other is not None and i==length:
    link(v,other);break
   w=len(adj);adj.append([]);link(v,w);v=w
   if (i+off)%2:sites.append(w)
 for l in (a,b,c):
  if l:addpath(0,1,l,0)
  else:addpath(0,None,7,0);addpath(1,None,8,1)
 gaps={}
 for x in sites:
  routes={y:set()for y in sites if y!=x}
  def dfs(p):
   if p[-1] in routes:routes[p[-1]].add(len(p)-1)
   for w in adj[p[-1]]:
    if w not in p:dfs(p+[w])
  dfs([x]);gaps[x]={y:tuple(sorted(z))for y,z in routes.items()}
 def find(ds):
  if not ds:return True
  x=min(ds,key=lambda i:len(ds[i]))
  for y in ds[x]:
   dd={w:[v for v in t if ok(y,v,gaps[x][w],ignore_marks)]for w,t in ds.items()if w!=x}
   if all(dd.values())and find(dd):return True
  return False
 return find(dict.fromkeys(sites,range(9)))
if __name__=='__main__':
 # Zero denotes any odd arm at least 17. Different rays stay disjoint.
 kinds=(*range(1,17,2),0)
 total=powers=0
 per={}
 for ls in combinations_with_replacement(kinds,3):
  if ls.count(1)>=2:continue
  total+=1
  if power_pair(ls):powers+=1;continue
  assert not solve(*ls),ls
  per[ls[0]]=per.get(ls[0],0)+1
 assert total==156
 assert solve(1,5,5,ignore_marks=True) and solve(0,0,0,ignore_marks=True)
 print('legal length classes:',total,'power-cycle classes:',powers,'unsatisfiable depth assignments:',total-powers)
 print('nontrivial classes by shortest arm (0 means all long):',per)
 print('positive controls with depth conflicts disabled: full theta and disconnected polar stars')
