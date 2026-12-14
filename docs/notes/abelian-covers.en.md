# Cycles of length divisible by four in maximal abelian covers

[中文原文](abelian-covers.zh.md) · [Catalogue](../library.en.md#n001) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written result. No complete Lean proof is claimed.

Let $H$ be a connected finite simple graph on $n$ vertices, other than $K_1,K_2$, with all but at most two vertices of degree at least three.

1. Its infinite maximal abelian cover contains a simple cycle of every sufficiently large length divisible by four.
2. For each integer $m\ge4n+16$, its full mod-$m$ homology cover contains a simple power-of-two cycle of length less than $4(n^2+10n)$. The modulus may be an odd prime.

Both covers use all homology coordinates of the directed edge counts. Arbitrary abelian covers can identify more vertices, so the type of cover is part of the second assertion. The result applies to cubic graphs and pieces with one or two ports, and allows higher degrees.

## When paths meet in the cover

Put $r=|E(H)|-n+1$. Orient each edge arbitrarily. For a walk count forward minus backward traversals of each edge. If two paths start at the same base vertex and have the same endpoint, their lifts from a common initial lift end together precisely when these integers agree, or agree edge by edge modulo $m$ in the finite version. This describes the two connected covers. The difference of the counts is an integral cycle. A graph has no two-dimensional cells, so the homology class is zero exactly when the edge-count vector is zero. With a spanning tree it suffices to record the $r$ nontree edges. The deck groups are $\mathbb Z^r$ and $(\mathbb Z/m)^r$ respectively.

The integral version is the maximal abelian cover. Paths from a basepoint and one-chains give an equivalent model. [Baez's description](https://math.ucr.edu/home/baez/crystal.pdf)

By Bondy–Vince there are two distinct simple cycles $C,D$ of lengths $c\le d$ differing by one or two. Thus $g=\gcd(c,d)$ divides two. Choose an edge $e_C$ of $C$ outside $D$ and an edge $e_D$ of $D$ outside $C$, oriented along their respective cycles. Use their signed traversal counts as lattice coordinates $(x,y)$. A turn around $C$ increases $x$ by one without changing $y$, and similarly for $D$. To check the lattice shapes below we will still use all edge coordinates, especially at corners. [Bondy–Vince](https://people.clas.ufl.edu/avince/files/Cycles.pdf)

## Disjoint cycles

Take a shortest connecting path $P$ of length $s$ between the two cycles. Its interior avoids both cycles. Use its ends as the starting points on $C,D$. For integers $i,j\ge4$ lift the closed walk

$$
C^i\,P\,D^j\,P^{-1}\,C^{-i}\,P\,D^{-j}\,P^{-1}.
$$

All directed counts cancel, so the lift closes. The two runs of $C$ lie on $y=0,j$ and those of $D$ on $x=0,i$. Each run is simple since a complete turn changes its own coordinate by one in a fixed direction. Runs of the same type are disjoint. Those of different types project to disjoint vertex sets. The interiors of the four copies of $P$ are disjoint at four distinct corner coordinates. Hence the lift is a simple cycle of length

$$2(ic+jd+2s)$$

The argument also works modulo $m$ when $i,j<m$.

## Intersecting cycles

If the cycles share edges, each component of the intersection containing an edge is a path since the simple cycles are distinct. Select one such component, take one end $z$ as common basepoint and orient both cycles to start along the common path from $z$. Let its length be $t$. The two edges leaving $z$ in the negative directions differ from each other and from the shared positive edge. If only vertices are shared, choose any common vertex $z$, orient arbitrarily and set $t=0$.

For $i,j\ge4$ traverse the lattice polygon

$$
(0,0),\ (i,0),\ (i,2),\ (2,2),\ (2,j),\ (0,j),\ (0,0).
$$

Replace a horizontal unit step by $C$ or $C^{-1}$ and a vertical step by $D$ or $D^{-1}$, each time starting and ending at lifts of $z$. The total signed counts are zero. The lift closes and the six runs have total length $2(ic+jd)$.

For intersections, a horizontal run has fixed $y$ and $x$ varies monotonically along the lattice segment. The vertical case is symmetric. Each turn passes its exclusive edge exactly once, making the run simple. Nonadjacent lattice segments are disjoint, so their lifts cannot meet. Adjacent runs can meet only at the coordinates of their common corner. Follow the two runs outwards from there. The portions with unchanged corner coordinates are initial simple arcs of $C,D$ that have yet to cross their exclusive edges. Even if they meet again in the base, another meeting in the cover requires identical signed counts on every edge. Two simple paths from the same start with identical signed counts coincide, since a directed path's edge set determines its order. The same holds modulo $m\ge3$ because each coordinate difference on these initial arcs has absolute value at most two.

Thus adjacent runs meet exactly in their common initial segment from the corner. Only $(0,0)$ and $(2,2)$ have both outward directions positive. Cancel the backtrack of length $t$ in each direction at each of these corners. The other four intersections are single vertices. Each lattice side uses at least two full turns and $t<\min(c,d)$, so the cancellations at its ends cannot exhaust it. The resulting simple cycle has length

$$2(ic+jd-2t).$$

Modulo $m$, choose $i,j<m$ so the lattice figure stays in a range with distinct coordinates and the same proof applies.

## Choosing the length

Both cases give lengths $2(ic+jd+\eta)$, with $\eta=2s$ or $-2t$, even and of absolute value at most $2n$. For a sufficiently large even integer $Q$ we have $g\mid Q-\eta$. Among the $d/g$ consecutive integers $4\le i\le d/g+3$ choose a solution of $ic\equiv Q-\eta\pmod d$. Put $j=(Q-\eta-ic)/d$. If $Q\ge T=cd+4(c+d)+2n$, then $j\ge4$. The resulting $2Q$-cycles in the infinite cover supply all sufficiently large multiples of four.

Now choose $Q$ a power of two in $[T,2T)$. We have $i\le n+3$ and

$$j<2c+8c/d+8+6n/d\le4n+16,$$

since $3\le c\le d\le n$. Thus $m\ge4n+16$ suffices in the finite cover and $2Q<4T\le4(n^2+10n)$.

## Which covers can remove power cycles from the base?

In an ordinary double cover the full preimage of a simple base cycle consists either of two cycles of unchanged length or of one of twice the length. A finite tower of double covers therefore preserves the existence of a power length if the base has one. If a one-port piece with all other degrees at least three and one degree-two port has no power cycle, joining two copies at the ports by a bridge already gives a counterexample to the conjecture.

For an odd prime $p$ every simple base cycle has nonzero directed edge vector of order $p$ modulo $p$. Its lifted cycles therefore have length $p$ times the original length. This removes all power lengths coming directly from simple base cycles at once. The theorem shows that for $p\ge4n+16$ a new power cycle appears whose projection is a closed walk with repeated vertices.

The result for $m\ge4n+16$ survives small deletions. Let $L<4(n^2+10n)$ be the constructed length. Counting multiplicities, the deck group gives $m^r$ translates. A vertex lies in at most $L$ of them since at most one group element sends a given cycle vertex to it. The same holds for edges by fixing one endpoint. Deleting fewer than $m^r/L$ vertices or edges in total, including mixed deletions, leaves an $L$-cycle. Selecting a cycle and removing all translates meeting it eliminates at most $L^2$ translates. Thus there are at least $\lceil m^r/L^2\rceil$ vertex-disjoint $L$-cycles.

Label the edges of a finite double cover by zero or one on the base. Deleting a lifted edge $\tilde e$ eliminates **all power cycles lifted from simple base cycles** exactly when every base power cycle uses its projection $e$ and each such base cycle has odd label sum. The first condition ensures each preimage meets the fiber of $e$. The second makes the preimage one cycle. With an even label sum at least one of the two disjoint cycles would survive. These conditions only address lifts of simple base cycles. In any finite tower of double covers, a set of edges or vertices meeting all lifted power cycles must project to a set meeting every base power cycle.

A supplementary check takes $i=j=4$ in the mod-five cover and examines all 12,600 pairs of intersecting simple cycles in $K_6$ differing in length by one or two. It builds lifts edge by edge, cancels ordinary and cyclic backtracks and checks vertex distinctness and the length formula. [Finite check](../../computations/verify_abelian_rectangles.py)

## A closed-walk criterion for signed double covers

Take a base closed walk $v_0e_1v_1\cdots e_Lv_L$ with $v_L=v_0$. In the double cover with labels $z_e\in\mathbb F_2$, walking $i$ steps from sheet zero ends on sheet $s_i=\sum_{j\le i}z_{e_j}$. This lifts to a simple $L$-cycle exactly when $L\ge3$, $s_L=0$ and $s_i+s_j=1$ for each $0\le i<j<L$ with $v_i=v_j$. The pair $(v_i,s_i)$ uniquely specifies the lifted vertex. Three occurrences of a vertex among the first $L$ positions make the equations inconsistent. The binary linear system also decides whether any labeling gives the prescribed walk a simple lift.

If an odd subfamily of a family of base $L$-cycles has empty edgewise symmetric difference, no double cover can double all their lengths. Their label sums add to zero, whereas an odd number of ones sums to one. At least one base cycle therefore lifts to two disjoint $L$-cycles, so deleting any single vertex or edge leaves one. Conversely, without such an odd dependency the equations requiring every label sum to be one are consistent. This concerns only the specified simple base cycles.

For each of the archived one-port pieces of orders 23, 25, 27, 29, 31 and 33, **three** 16-cycles can be chosen with the third edge set equal to the symmetric difference of the first two. Every double cover retains a 16-cycle. The program provides the three vertex sequences in each case. The six counts of 16-cycles are 111, 181, 124, 180, 201 and 277. One signed cover of these pieces cannot leave 32 as the only power length. [Six certificates](../../computations/verify_cap_lifts.py)

## Iterating integral maximal abelian covers a fixed number of times

Set $X_0=H$ and repeatedly take $X_{k+1}$ to be the integral maximal abelian cover of $X_k$. Each finite stage $k\ge1$ contains a simple power cycle. The first was proved above. Iterated commutator subgroups are characteristic in $\pi_1(H)$, so every $X_k$ is also a regular cover of $H$. Since it covers the infinite $X_1$, its deck group over the original base is infinite. Any finite cycle has a translate disjoint from it. For any two fixed vertices at most one deck transformation sends the first to the second, so only finitely many translates can meet the cycle.

Suppose $X_k$ has an $L$-cycle with $L=2^a$. Take two disjoint translates and a shortest connecting path of length $s$. In $X_{k+1}$ closing is again determined by directed counts edge by edge. Take one turn around the first cycle for each horizontal lattice step and one around the second for each vertical step, using a copy of the connecting path at each change of direction.

Put $h=L-1$. In the rectangle $[0,i]\times[0,j]$ walk from $(0,0)$ along the bottom to $(i,0)$, then along a monotone staircase of $h$ successive up-and-left pairs to $(0,j)$, returning down the left edge. Require positive run lengths and reach abscissa zero only on the final leftward run. For any $i,j\ge h$ write each of $i,j$ as a sum of $h$ positive integers. The polygon has $2h+2$ corners and perimeter $2(i+j)$. The lift has length

$$2(i+j)L+(2h+2)s=2L(i+j+s).$$

It is simple. Horizontal runs lie in distinct rows and vertical runs in distinct columns. Horizontal and vertical runs project to disjoint base cycles. The connecting paths have interiors disjoint from those cycles and lie at distinct corner coordinates. All signed edge counts cancel, giving closure in the integral maximal abelian cover. Take $i=h$ and choose $i+j+s$ to be a sufficiently large power of two to complete the induction. The length may depend on the chosen stage.
