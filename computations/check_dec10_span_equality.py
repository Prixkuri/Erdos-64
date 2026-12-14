from check_dec10_all_span_cases import trans,potential,Fraction
from collections import defaultdict,Counter
def tight(E):
 h=potential(E,Fraction(2,3)) if E else {};D=defaultdict(list);R=defaultdict(list)
 for u,v,w in E:
  if h[v]==h[u]+3*w-2:D[u].append(v);R[v].append(u)
 def reach(x,A):
  S={x};s=[x]
  while s:
   for v in A[s.pop()]:
    if v not in S:S.add(v);s.append(v)
  return S
 Cs=[]
 left=set(h)
 while left:
  x=next(iter(left));cc=reach(x,D)&reach(x,R);left-=cc
  if len(cc)>1 or x in D[x]:
   if all(sum(v in cc for v in D[u])==1 for u in cc):
    x=min(cc);s=x;t=''
    while True:
     t+=s[-1];s=next(y for y in D[s] if y in cc)
     if s==x:break
    Cs.append(min(t[i:]+t[:i] for i in range(len(t))))
   else:Cs.append(('SCC',len(cc),sum(sum(v in cc for v in D[u]) for u in cc)))
 return tuple(sorted(Cs))
table=[
"- 0 1/3 4/7 - 0 1/5 2/5 2/3 2/3",
"0 0 - 0 0 0 0 0 0 0",
"- 4/9 1/5 0 1/2 1/3 2/7 4/7 4/7 4/7",
"1/5 4/11 0 6/13 4/13 8/15 - 8/15 2/3 2/3",
"1/2 0 2/7 2/5 - 4/7 4/17 1/2 14/25 14/25",
"0 0 - 0 0 0 0 0 0 0",
"1/2 8/15 1/2 10/17 1/2 14/23 1/2 10/17 2/3 2/3",
"1/2 8/15 1/2 10/17 1/2 14/23 1/2 10/17 2/3 2/3",
]
def check_rate(E,q):
 h=potential(E,q);assert h is not None
 s={u for u,v,w in E}|{v for u,v,w in E}
 active=[(u,v) for u,v,w in E if h[v]==h[u]+w*q.denominator-q.numerator]
 # A nonempty subgraph in which every vertex has a successor contains a tight circuit.
 while True:
  new={u for u,v in active if v in s}
  if new==s:break
  s=new
 assert s
if __name__=='__main__':
 for d in range(2,10):
  for r,rate in enumerate(table[d-2].split()):
   E=trans(d,r)
   if rate=='-':assert not E;continue
   check_rate(E,Fraction(rate))
   c=tight(E)
   allowed={2:'+0-',5:'+-+00-',8:'+-+-0-0-0-+-+0+0+0',9:'+-+-0-0-0-+-+0+0+0'}
   expect=(allowed[d],) if d in allowed and r>=8 else ()
   assert c==expect
   if c:print(d,r,c[0],len({x for u,v,w in E for x in (u,v)}))
 for w in ('+0-','+-+00-','+-+-0-0-0-+-+0+0+0'):
  p={i for i,s in enumerate(w) if s=='+'};m={i for i,s in enumerate(w) if s=='-'}
  shifts=[d for d in range(len(w)) if {(i+d)%len(w) for i in p}==m]
  assert shifts==[{3:2,6:5,18:9}[len(w)]]
 print('80 exact local rates and tight components verified')

def check_large_span_patch():
    word='+-+-0-0-0-+-+0+0+0'
    def has_cycle(i):
        start=(i,0)
        def rec(path):
            x,y=path[-1]
            s=word[(x+9*y)%18]
            cand=[(x-1,y),(x+1,y)]
            if s!='0':cand.append((x,y+(1 if s=='+' else -1)))
            for v in cand:
                if v==start and len(path) in (4,8,16):return True
                if len(path)<16 and v not in path and rec(path+[v]):return True
            return False
        return rec([start])
    assert not any(has_cycle(i) for i in range(18))

if __name__=='__main__':check_large_span_patch()
