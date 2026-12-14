from verify_dec10_span_density import potential,Fraction
from functools import lru_cache
def trans(d,r):
 n=2*d+r;q=8; G=[set() for _ in range(n)]
 for s in [0,d,-d]:
  for j in range(q-1):
   a,b=(s+j)%n,(s+j+1)%n;G[a].add(b);G[b].add(a)
 if n in (4,8,16) and all((i+1)%n in G[i] for i in range(n)):return []
 E=[]
 def path(a,b,k,seen):
  if a==b:return k in (3,7,15)
  if k==15:return False
  return any(path(v,b,k+1,seen|{v}) for v in G[a]-seen)
 def visit(word,m,skip):
  k=len(word);x=k%n
  if k==q: E.append((word[:-1],word[1:],int(word[-1]!="0")));return
  if x not in m:visit(word+'0',m,skip|{x})
  if x in skip:return
  for ch,off in [('+',d),('-',-d)]:
   if ch=='-' and r==0:continue
   y=(x+off)%n
   if y in skip:continue
   if x in m or y in m:
    if m.get(x)==y:visit(word+ch,m,skip)
    continue
   if path(x,y,0,{x}):continue
   m[x]=y;m[y]=x;G[x].add(y);G[y].add(x)
   visit(word+ch,m,skip)
   del m[x],m[y];G[x].remove(y);G[y].remove(x)
 visit('',{},set())
 return E
if __name__=='__main__':
 total=maxpot=0
 for d in range(2,10):
  for r in range(10):
   e=trans(d,r)
   h=potential(e,Fraction(2,3)) if e else {}
   assert h is not None and all(h[v]>=h[u]+3*w-2 for u,v,w in e)
   total+=len(e);maxpot=max([maxpot,*h.values()])
 print('80 cases;',total,'transitions; maximum potential',maxpot)
