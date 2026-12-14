# Matchings between two cycles from generalized arithmetic progression boxes

[中文原文](eg64-cycle-permutation-progression-boxes.zh.md) · [Catalogue](../library.en.md#n069) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

The red and blue base cycles each have $n$ vertices labeled by $\mathbb Z/n$. Let $r_1\cdots r_d=n$ and let $z=(z_1,\ldots,z_d)$ range over the integer box $0\le z_i<r_i$. Take two linear forms

$$X(z)=\sum_i A_i z_i,\qquad Y(z)=\sum_i B_i z_i\pmod n.$$

Suppose each maps the parameter box bijectively to $\mathbb Z/n$. Join $(X(z),Y(z))$ by matching edges. Adding constants to the forms only rotates the base cycles. Assume $n\ge3$ below.

**Theorem.** If every $r_i$ is odd, the graph has a 4- or 8-cycle in any dimension. If $d=2$ and $r_1,r_2\ge3$, the same conclusion holds also for even side lengths. The 4-cycle uses two matching edges and the 8-cycle four.

### Centered boxes of odd side lengths

Put $e_i=(r_i-1)/2$. After translating the box to $\prod_i[-e_i,e_i]$, each projection is still a complete residue system. Thus the centered box contains vectors $U,V$ with $X(U)=1$, $Y(V)=1$ in $\mathbb Z/n$. In each coordinate the span of $0,U_i,V_i,U_i+V_i$ is $|U_i|+|V_i|\le r_i-1$. Hence one can choose a single lattice point $z$ such that

$$z,\quad z+U,\quad z+V,\quad z+U+V$$

all lie in the original box. If $U=\pm V$, two matching edges have adjacent positions on both tracks and give a 4-cycle. Otherwise the four parameters are distinct. The two red edges in direction $U$ are vertex-disjoint, as are the two blue edges in direction $V$. Together with the four matching edges they form an 8-cycle.

### Carries in two dimensions

Write the box as $0\le a<r$, $0\le b<s$, with $r,s\ge3$. On the parameter set let $T_R$ increase the red coordinate by one and $T_B$ the blue coordinate by one. Each permutation is an $n$-cycle. If $T_RT_Bz=T_BT_Rz$ at a single $z$, the unit square argument applies. If $T_Rz=T_Bz$ the tracks share a pair of adjacent matching positions. If $T_RT_Bz=z$ there is again such a pair. Apart from these coincidences the four positions are distinct since neither permutation has fixed points.

First write $X(a,b)=Aa+Bb$. Let $\zeta$ be a primitive $n$th root of unity. Since $X$ runs over all residues,

$$\left(\sum_{a=0}^{r-1}\zeta^{Aa}\right)
  \left(\sum_{b=0}^{s-1}\zeta^{Bb}\right)=0.$$

If the second factor vanishes, the additive order of $B$ in $\mathbb Z/n$ divides $s$. The $s$ images for fixed $a$ are distinct, so the order is exactly $s$. Thus $B=rB'$ and $\gcd(B',s)=1$. As $a$ varies the images occupy all residues modulo $r$, so $\gcd(A,r)=1$. If the first factor vanishes, interchange the coordinates.

Take $1\le c<r$ representing $A^{-1}\pmod r$, write $Ac=1+rK$ and put $\varepsilon_c(a)=\lfloor(a+c)/r\rfloor$. On the parameter group $\mathbb Z_r\times\mathbb Z_s$,

$$T_R(a,b)=\bigl(a+c,\ b+(A\varepsilon_c(a)-K)(B')^{-1}\bigr).$$

This follows by requiring the new red coordinate to exceed the old one by one modulo $n$. Blue has the same form, possibly with the coordinates interchanged.

Suppose the red carry depends on $a$ and the blue carry on $b$. Choose a larger constant class $I\subseteq\mathbb Z_r$ and $J\subseteq\mathbb Z_s$ for each carry function. Both have strict majority. For example the red class sizes are $r-c,c$. Equality would give $c=r/2$, contradicting $\gcd(c,r)=1$ and $r\ge3$. For $a\in I$ the red step is a constant vector $(c,u)$ and for $b\in J$ the blue step is $(v,h)$. Choose $a\in I\cap(I-v)$ and $b\in J\cap(J-u)$, possible by the strict majorities. Starting at $(a,b)$, taking the steps in either order adds the same constant vectors and gives the required square.

If both carries depend on $a$, denote the first-coordinate steps by $c,e$. Adding $c,e$ in either order gives the same total number of carries, so

$$\varepsilon_c((a+e)\bmod r)-\varepsilon_c(a)
 =\varepsilon_e((a+c)\bmod r)-\varepsilon_e(a).$$

Choose $a$ in the larger constant class of $\varepsilon_c$ with $a+e$ also in that class. Both sides of the identity then vanish. Thus the second-coordinate increment for red is the same before and after the blue step, and likewise the blue increment is unchanged by red. For this $a$ and any $b$ the steps commute. If both carries depend on $b$, interchange coordinates. This proves the theorem.

### Small doubling without a cover by boundedly many modular lines

Let odd primes $p$ tend to infinity, $n=p^2$, $k=\lfloor\sqrt p\rfloor$. Take

$$ X(a,b)=ka+pb,\qquad Y(a,b)=pa+kb\pmod {p^2},
 \qquad 0\le a,b<p.$$

The residue $X\bmod p$ determines $a$ uniquely, then $X$ determines $b$. For $Y$ the order is reversed. Thus we have a perfect matching. Write $S$ for its coordinate set. The determinant $k^2-p^2$ is a unit modulo $p^2$. Adding the parameter box to itself lets each coordinate range from $0$ to $2p-2$, with all ordered pairs still distinct modulo $p^2$. Hence

$$|S+S|=(2p-1)^2<4|S|.$$

Any nontrivial affine congruence line $uX+vY=w\pmod{p^2}$ meets $S$ in at most $p$ points. If at least one of $u,v$ is a unit modulo $p$, reduction modulo $p$ gives a proper line on the parameter plane $\mathbb F_p^2$, each parameter point used once. If both are divisible by $p$, there is no solution or division by $p$ gives a proper line modulo $p$. We exclude identities with both coefficients zero modulo $p^2$. Thus any fixed number $h$ of lines, even varying with $p$, covers at most $hp=o(n)$ matching edges.

All four track coordinates of the two generators tend to infinity. Moreover, uniformly for every nonzero integer vector $(u,v)$ with $|u|,|v|\le p^{1/4}$, both $ku+pv$ and $pu+kv$ have circular absolute values tending to infinity. If the $p$ term of the first expression is nonzero the absolute value is at least $p-kp^{1/4}$, otherwise it is at least $k$. The same holds for the second expression. Both absolute values are below $p^2/2$ in this range, so circular distance does not change the estimates. Thus in a fixed-size grid window in the two original parameters, nonzero parameter differences can give very long arcs on both tracks simultaneously.

Nevertheless this family contains linearly many vertex-disjoint 8-cycles. Take an integer solution of $ku+pv=1$ with $|u|\le(p-1)/2$, so $|v|\le k/2+1/p$. Use $U=(u,v)$ and $V=(v,u)$ in the square above. For sufficiently large $p$, $U\ne\pm V$ since otherwise $(k+p)u=1$ or $(k-p)u=1$. The number of possible starting points is exactly

$$ M=(p-|u|-|v|)^2\ge (1/4-o(1))p^2.$$

Each parameter point lies in squares from at most four starts. Selecting a square discards at most sixteen intersecting starts, giving at least $M/16$ disjoint 8-cycles. If the actual matching differs in $e$ positions, discard at most $4e$ affected starts first. Hence for fixed $\eta>0$ there are still $\Omega_\eta(n)$ disjoint 8-cycles when $e\le(1/16-\eta)n$.

### The shortest power cycle of a three-dimensional box with even sides can have length sixteen

Take any odd positive integer $m$ and set $n=48m$. Use the full box of side lengths $(3m,4,4)$ with linear forms

$$X(a,b,c)=16a+23b+36c,\qquad Y(a,b,c)=32a+25b+4c\pmod n.$$

First let $m=1$. Recover $b$ from $X\bmod4$. From $(X-23b)/4=4a+9c\bmod12$, reduce modulo three to recover $a$, then recover $c$. Likewise $Y\bmod4$ gives $b$, and from $(Y-25b)/4=8a+c\bmod12$ reduction modulo four gives $c$, then $a$. Both projections are bijective. In general adding three to $a$ increases $X,Y$ by $48,96$ respectively, and two is invertible modulo $m$, so both remain bijective. Reducing the track labels modulo $48$ gives a graph covering inducing a bijection on the neighbors of each vertex.

On the base graph put $\pi(X(a,b,c))=Y(a,b,c)$ and write $\|z\|$ for shortest circular distance modulo $48$. The table uses all $48$ positions with $0\le a<3$, $0\le b,c<4$.

| Red step $u$ | Values of $\Vert \pi(x+u)-\pi(x)\Vert$ as $x$ varies |
|---:|---|
| 1 | 7, 15, 17, 23 |
| 2 | 2, 10, 22 |
| 3 | 5, 13, 19, 21 |
| 4 | 12, 20 |
| 5 | 3, 5, 19 |

A 4- or 8-cycle using two matching edges needs short arc lengths summing to two or six. Neither occurs in the table. For an 8-cycle with four matching edges all four track arcs must have length one. Fix a red edge $(x,x+1)$. For $\epsilon,\epsilon'\in\{-1,1\}$ put $y=\pi^{-1}(\pi(x)+\epsilon)$ and $z=\pi^{-1}(\pi(x+1)+\epsilon')$. Among all $48\cdot4$ choices with distinct red positions the resulting distances $\|y-z\|$ are exactly $3,5,\ldots,23$, never one. More matching edges require length at least twelve. The base graph is triangle-free and hence has girth at least five. A 4- or 8-cycle in a cover would project to a cyclically nonbacktracking closed walk. If a vertex repeats, splitting there gives two nonempty closed walks without internal backtracking, each containing a simple cycle, totaling at least ten steps. A simple projection contradicts the base calculation directly. Thus all covers lack 4- and 8-cycles.

In the graph for every $m$ the following are actual matching positions.

$$(0,0),\quad(9,-113),\quad(n/2+66,-114),\quad(n/2+65,-1)\pmod n.$$

Corresponding parameters are $(0,0,0)$, $(-6,3,1)$, $(2+3(m-5)/2,2,3)$ and $(2+3(m-3)/2,3,1)$, reducing $a$ modulo $3m$. Travel nine steps on red from zero, one on blue from $-113$ to $-114$, one on red from $n/2+66$ to $n/2+65$, and one on blue from $-1$ to zero. The red arcs are disjoint already under projection modulo $48$, since the third red endpoint is always $42$ modulo $48$. The blue arcs are likewise disjoint. Adding the four matching edges gives a simple cycle of exactly sixteen steps.
