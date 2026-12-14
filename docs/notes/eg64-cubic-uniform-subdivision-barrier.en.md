# Linear degree deficit for uniformly subdivided subgraphs in cubic graphs

[中文原文](eg64-cubic-uniform-subdivision-barrier.zh.md) · [Catalogue](../library.en.md#n062) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Replace each edge of a finite simple graph $Q$ by a two-edge path with its own new midpoint. Write the result as $Q^{(1)}$. Its simple cycle lengths are exactly twice those of $Q$. If $Q^{(1)}$ is a subgraph of a minimum-order counterexample and $Q$ has minimum degree at least three, then $Q$ is a strictly smaller counterexample. If $Q$ is connected with just one degree-two vertex and all others of degree at least three, identifying two copies at that vertex also gives a smaller counterexample. Indeed for $b$ vertices of $Q$, $|E(Q)|\ge(3b-1)/2$, while the repair uses only $2b-1<b+|E(Q)|$ vertices. We consider whether a cubic host forces such a subgraph.

**Theorem.** With probability tending to one as $n$ tends to infinity through even integers, a uniform simple cubic graph on $n$ vertices has the following property. For every nonempty simple graph $Q$ whose $Q^{(1)}$ is a subgraph, if $p$ vertices of $Q$ have degree three and $t$ have degree at most two, then $t\ge p/200$. Thus each such $Q$ has average degree at most $3-1/201$. Moreover with probability tending to one all such $Q$ having at least one cubic vertex have at least two vertices of degree below three.

For each fixed integer $g\ge3$ and fixed power of two $P\ge\max\{4,g\}$, arbitrarily large 3-connected simple cubic graphs have both properties, girth at least $g$ and a $P$-cycle. Thus even allowing some low-degree vertices, high girth, 3-connectivity and minimum degree three alone cannot guarantee a uniformly subdivided projection repairable with few extra vertices. These examples contain prescribed power-of-two cycles.

## Saturated branch vertices

Suppose $G$ is cubic and contains $Q^{(1)}$. Let $S$ be the set of vertices in $G$ corresponding to cubic vertices of $Q$, with $|S|=p$. All three host edges incident to each are already used by the subdivision. Thus $S$ is independent and each neighbor of $S$ is an actual midpoint with at most two neighbors in $S$. When a midpoint has just one neighbor in $S$, the other end of its base edge must have low degree. Write $\ell$ for the number of these midpoints, so $\ell\le2t$. If $c$ midpoints have two neighbors in $S$, then $2c+\ell=3p$ gives

$$ |S\cup N_G(S)|=(5p+\ell)/2,\qquad |E(G[S\cup N_G(S)])|\ge3p. $$

We show that with probability tending to one every nonempty $S$ with these neighborhood properties satisfies $\ell>\gamma p$ for $\gamma=1/100$. Together with $\ell\le2t$ this proves the first assertion.

## Edge counts of small sets

In the configuration model give each of $n$ labeled vertices three half-edges and choose a uniform perfect pairing. For each fixed $\delta>0$ there exists $\eta>0$ such that with probability tending to one every nonempty set of at most $\eta n$ vertices induces fewer than $(1+\delta)$ times its size in edges. For a set of size $s$ put $j=\lceil(1+\delta)s\rceil$. If $2j>3s$ it cannot contain $j$ edges. Otherwise enumerate the vertex set, $2j$ half-edges and a pairing of them to obtain the upper bound

$$\binom ns\binom{3s}{2j}\frac{(2j-1)!!}{(3n-1)(3n-3)\cdots(3n-2j+1)}
 \ \le\ \bigl[C(s/n)^\delta\bigr]^s \quad(s\le n/2),$$

for some constant $C$. Here use $\binom ns\le(en/s)^s$, $\binom{3s}{2j}\le 8^s$, $(2j-1)!!\le(3s)^j$ and $3n-2j+1\ge3n/2$. Choose $C\eta^\delta<1/2$. Sum $[Cn^{-\delta/2}]^s$ for $s\le\sqrt n$ and $2^{-s}$ for $\sqrt n<s\le\eta n$.

Fix $\delta=1/20$. When $\ell\le p/4$, the set $S\cup N(S)$ has edge-to-vertex ratio at least $6/(5+1/4)>1+\delta$ and size at most $21p/8$. Taking $\alpha=\eta/4$, with probability tending to one all such sets with $1\le p\le\alpha n$ are excluded. Only $p\ge\alpha n$ remains.

## First moment at linear scale

Let $b=n-p-\ell-c$ count vertices outside $S$ with no neighbor in $S$. Count only feasible nonnegative integers $p,\ell,c,b$ with $c=(3p-\ell)/2$. The expected number of independent sets $S$ with prescribed counts is

$$\binom np\frac{(n-p)!}{\ell!\,c!\,b!}\,3^{\ell+c}(3p)!\,
       \frac{(3n-6p-1)!!}{(3n-1)!!}.$$

Choose $S$ and partition the remaining vertices into three classes. Each vertex in the classes with one or two neighbors gives three choices of half-edges. Bijection of these selected half-edges with all half-edges of $S$, followed by pairing the remaining half-edges, gives this expression. In the configuration model adjacencies here count edge multiplicity. Conditional on simplicity these are the ordinary neighbor counts of the preceding section.

Put $x=p/n,y=\ell/n$ and $\phi(z)=z\log z$ with $\phi(0)=0$. Logarithms are natural. By Stirling's formula the logarithm of the expectation is $nF(x,y)+O(\log n)$ uniformly over all feasible counts, where

$$
\begin{aligned}
F(x,y)={}&-\phi(x)-\phi(y)-\phi((3x-y)/2)-\phi(1-(5x+y)/2)\\
&+\tfrac{3x+y}{2}\log3+\phi(3x)+\tfrac12\phi(3-6x)-\tfrac12\phi(3).
\end{aligned}
$$

Feasibility forces $x\le2/5$. First take $y=0$ and write $f(x)=F(x,0)$. For $0<x<2/5$ put $u=x/(2(1-2x))$. Direct differentiation gives

$$ f'(x)=\tfrac12\log\!\bigl(16u(1-u)^5\bigr). $$

For $0<x\le1/10$ we have $16u\le10x$. Integrating from $f(0)=0$ gives $f(x)\le(x/2)(\log(10x)-1)$. On $0\le u\le1$, the maximum of $16u(1-u)^5$ occurs at $u=1/6$ and is below $9/8$. Thus for $1/10\le x\le2/5$ we have $f(x)\le-1/20+(3/20)\log(9/8)<-1/32$.

Write $c'=(3x-y)/2,\ b'=1-(5x+y)/2$. Holding $x$ fixed, in the interior $\partial_y F=\log(\sqrt{3c'b'}/y)\le\log((9/4)\sqrt{x}/y)$. Integrate up to $y\le\gamma x$. The resulting upper bound increases with $y$, giving

$$F(x,y)-f(x)\le\gamma x\bigl(1+\log(9/(4\gamma))+\tfrac12\log(1/x)\bigr).$$

Set $\gamma=1/100$. For $x\le1/10$, add this to the bound on $f(x)$ and divide by $x$. The right side increases with $\log x$ and at $x=1/10$ equals $-1/2+\gamma(1+\log225+\tfrac12\log10)<0$. For $x\ge1/10$ the increment is at most $\frac1{250}(1+\log225+\tfrac12\log10)<1/32$, using $\log225<11/2$ and $\frac12\log10<6/5$. Hence $F(x,y)$ is uniformly negative on the closed feasible region with $x\ge\alpha,\ 0\le y\le x/100$. Summing over at most $(n+1)^2$ choices of $p,\ell$ gives expectation tending to zero.

If $Q$ has at least one cubic vertex and at most one low-degree vertex, simplicity forces $p+t\ge4$, so $p\ge3$. When $t=1$ at most two base edges meet the low-degree vertex, giving $\ell\le2$. For $t=0$ we have $\ell=0$. For $p\ge3$ the edge-to-vertex ratio of $S\cup N(S)$ is at least $6p/(5p+2)\ge18/17>1+1/20$. Thus the small-set estimate excludes these cases even for bounded $p$. At linear scale $\ell>\gamma p$ already precludes $\ell\le2$.

## High girth and a prescribed power-of-two cycle

The probability of simplicity in the configuration model tends to a positive constant. Conditional on simplicity it gives a uniform labeled cubic graph. Counts of cycles at fixed short lengths converge jointly to independent Poisson variables of positive means, and random simple cubic graphs are 3-connected with probability tending to one. Hence for $g,P$ above, the event of having no cycle shorter than $g$ and at least one $P$-cycle has asymptotically positive constant probability in simple graphs. Intersecting it with the established high-probability properties and 3-connectivity still gives positive probability. Increasing $g$ and $n$ successively also gives a sequence of diverging girth. See Wormald on the [joint distribution of short cycles](https://www.sciencedirect.com/science/article/pii/S0095895681800226) and [connectivity of random regular graphs](https://www.sciencedirect.com/science/article/pii/S0095895681800214).

These graphs also satisfy a local minimality property required of minimum counterexamples. In a connected cubic graph every nonempty proper vertex subset induces a vertex of degree at most two, since a subset keeping all three incident edges at every vertex would be closed under taking neighbors. Delete any edge of the whole graph and peel vertices below degree three repeatedly. The resulting 3-core is empty.

## Binary adjacency images of independent sets

The estimates also give a conclusion independent of subdivision representations. Let $A$ be the host adjacency matrix over the binary field. There is an absolute $\gamma'>0$ such that with probability tending to one a random simple cubic graph satisfies for every nonempty independent set $S$

$$|\operatorname{supp}(A\mathbf1_S)|\ge\gamma'|S|.$$

Now outside vertices may have three neighbors in $S$. Let $n_1,n_3$ count those with one and three neighbors respectively. Their sum is exactly the size of the binary image support. If the sum is at most $|S|/4$, the small-set argument still works since $|N(S)|=(3|S|+n_1-n_3)/2$. For the linear-scale count use four outside classes. Put $y=n_1/n,z=n_3/n$. The fractions with two and zero neighbors are $c=(3x-y-3z)/2$ and $b=1-x-y-z-c$. The half-edge choice factor becomes $3^{(y+c)n}$ with all half-edges selected at three-neighbor vertices. The four-class multinomial changes the entropy term in the exponent to $-\phi(x)-\phi(y)-\phi(z)-\phi(c)-\phi(b)$, leaving the other pairing terms unchanged. The new exponent is continuous on the closed feasible region and agrees with $f(x)$ at $y=z=0$. If it could not be made uniformly negative for $x\ge\alpha$ and $y+z\le\gamma' x$, take $\gamma'$ tending to zero and a convergent subsequence to get $\alpha\le x\le2/5$ with $f(x)\ge0$, impossible. Sum over the feasible integer counts to conclude.

In particular the cubic examples of arbitrarily prescribed high girth can also satisfy all the full-rank tests for induced forests with zero or one row deleted. Failure would give by the pairing argument a cubic projection or one with just a single degree-two vertex, both excluded by this theorem. This consequence uses girth at least five for simplicity of the pairing graph. See the [induced forest rank and pairing proof](forest-adjacency-rank.zh.md).

## Degree hypotheses in related work

Kuang, Lin and Wang prove that for fixed $t\ge2$ and sufficiently large $d$, a $K_{t,t}$-free graph of minimum degree at least $d$ contains an induced bipartite graph of average degree at least $\log d-16t\log\log d$. In a minimum-order counterexample every proper vertex subgraph has a vertex of degree at most two and the whole graph has a cubic vertex. Thus this high minimum degree assumption cannot hold in a counterexample of minimum order or its subgraphs. See [Kuang–Lin–Wang](https://arxiv.org/abs/2611.26277).

The theorem of Kühn and Osthus forces an induced subdivision of a prescribed graph under exclusion of $K_{s,s}$ and sufficiently high average degree. Branch path lengths may differ. The degree constraint theorem of Alon, Friedland and Kalai forces a cubic subgraph after an edge is added to a simple 4-regular graph. For a projection here one must also assign each projected edge two host edges and its own midpoint. The random graph theorem quantifies the deficit caused by this additional requirement in cubic hosts. See [Kühn–Osthus on induced subdivisions](https://doi.org/10.1007/s00493-004-0017-8) and [Alon–Friedland–Kalai, (1.1)](https://tau.ac.il/~nogaa/PDFS/Publications/Regular%20subgraphs%20of%20almost%20regular%20graphs.pdf).
