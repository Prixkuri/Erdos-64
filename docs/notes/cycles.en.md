# Cycles on equal-depth leaves and power-of-two cycle lengths

[中文原文](cycles.zh.md) · [Catalogue](../library.en.md#n019) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

The statements below apply to subgraphs of any finite simple graph satisfying the listed conditions. They exclude a class of candidate counterexamples but do not cover all graphs of minimum degree at least three. No priority assessment is made.

## A cycle-length test using paths in a tree

Take distinct vertices $v_0,\ldots,v_{m-1}$ of a tree at the same tree distance $h\ge1$ from their lowest common ancestor $a$. Retain only the subtree from $a$ to these vertices. Suppose a simple cycle visits them in index order, with a common length $w$ between consecutive marked vertices, and meets the subtree exactly at the marked vertices. Color each mark by the first step from $a$. At least two colors occur.

For any target length $p$, suppose $d=(p-2h)/w$ is an integer with $1\le d<m$ and some $v_i,v_{i+d}$ have different colors, indexing modulo $m$. Then the graph has a $p$-cycle. The tree path of length $2h$ and the directed cycle segment of length $wd$ meet only at their ends.

Conversely, if a set of target lengths is avoided, the circular color sequence must be invariant under every corresponding integer shift $d$ satisfying these conditions. Write $D$ for the set of shifts and $g=\gcd(m,D)$. Each residue class modulo $g$ is monochromatic, so each color count is divisible by $m/g$. This necessary condition cannot rule out target cycles of other shapes in the converse direction.

In particular take $w=1$. If the open interval $(2h,2h+m)$ contains consecutive powers of two $p,2p$ and there is no power cycle, then $g$ divides the difference $p$ of the two shifts, so $g$ is a power of two. Every color proportion therefore has denominator a power of two in lowest terms. If any reduced denominator has an odd prime factor, a power cycle exists. For odd $m$ we have $g=1$, contradicting the presence of at least two colors.

This test also excludes a class of cycle lengths for arbitrarily ordered equal-depth leaves, without knowing the branch sizes. Suppose a leaf cycle has length $m>6h$ and $4\nmid m$. For odd $m$ use the previous paragraph. For even $m$ mark just the even-indexed leaves, giving an odd number $m/2$ of marks with spacing $w=2$. Their distance from their own lowest common ancestor is some $1\le h'\le h$. The least power of two $p$ strictly above $2h'$ and its double are both strictly below $2h'+m$. The difference of the two allowed shifts is $p/2$, also a power of two. Thus the color period divides both the odd number $m/2$ and $p/2$, forcing period one. This contradicts branching below the lowest common ancestor.

## Equal-depth cubic trees with an arbitrary leaf cycle

The root has three children, every other internal vertex has two, and all leaves have depth $h\ge1$. Arrange all $m=3\cdot2^{h-1}$ leaves in any simple cycle. Every resulting vertex has degree three. There is no plane embedding condition on leaf order. The graph always contains a power cycle.

Each of the three root branches has $2^{h-1}$ leaves. For $w=1$ it suffices to choose a power $p$ with $1\le d=p-2h<m$ and $3\nmid d$. Then $m/\gcd(m,d)$ is divisible by three and cannot divide the size of one branch. The test gives a $p$-cycle.

For $h\ge5$ we have $m>6h$, true initially and preserved by doubling the left side at each step. The least power of two $p_0$ strictly above $2h$ has $p_0\le4h$ and $2p_0\le8h<2h+m$. The two powers give residues one and two modulo three in some order. At least one differs from $2h\bmod3$. For $h=1,2,3,4$ take respectively $p=4,8,8,16$. This also constructs a witness. Compute the shift and compare root branches of pairs of leaves at that shift until their colors differ.

## Leaves arranged in two cycles

**Proposition.** For the tree above with $8\nmid h$, arranging all leaves arbitrarily in one or two vertex-disjoint simple cycles forces a power cycle. Consider two cycles of lengths $m,n$. Each root branch has $a=2^{h-1}$ leaves, so $m+n=3a$.

Let $p$ be the smallest power of two strictly greater than $2h$. A leaf cycle of length $b>2p-2h$ admits shifts $p-2h$ and $2p-2h$. If no power cycle exists, its root colors are invariant under both shifts and hence under $g_b=\gcd(b,p,2h)=\gcd(b,2^{1+\nu_2(h)})$. Its contribution to every root branch is a multiple of $b/g_b$. This holds for monochromatic cycles as well.

First suppose both cycles satisfy the length inequality and neither length is a power of two. Write $m=2^sM,n=2^sN$. The two 2-adic valuations indeed agree and $s<h-1$. A length divisible by $a$ could only be $a$ or $2a$, and otherwise equal valuations follow from $m+n=3a$. Both $M,N$ are odd and greater than one. Put $g=g_m=g_n$. If three divides both $M,N$, every root branch size is divisible by three, contradicting the value of $a$. Otherwise $M,N$ are coprime, since their gcd divides $3a/2^s$ and neither is divisible by three. Thus the smaller is at least five and the larger at least seven.

If a branch receives $x$ leaves from the $m$-cycle, then $m/g\mid x$ and $n/g\mid a-x$. All three $x$ values lie in $[0,a]$, and their pairwise differences are divisible by $L=\operatorname{lcm}(m/g,n/g)$. But

$$\frac{L}{a}=\frac{3MN}{g(M+N)}\ge\frac{105}{12g}>1,$$

using $g\le8$ from $8\nmid h$ in the last step. The three values must be equal, forcing $3\mid m$, a contradiction.

If one cycle is short, the period still constrains the other. With period bound $g_b\le8$ for the long cycle, some root color occupies at least $\lceil g_b/3\rceil$ of the $g_b$ representative positions. Each branch has capacity $a$, so the long cycle has length at most $a g_b/\lceil g_b/3\rceil\le8a/3$. The short cycle has at least $a/3$ leaves. For $h\ge9$, $a/3>6h\ge2p-2h$. At least one cycle exceeds the threshold, and the other cannot be short either. For $h=7$, $g_b\le2$, so the long cycle has length at most $2a$ and the other at least $a=64>2p-2h=18$. For $h=6$, $g_b\le4$ gives the same upper bound $2a$, and $a=32>2p-2h=20$. In each of these cases at least one cycle is long.

For $h=5$, $a=16$, the lengths sum to 48 and the threshold is 22. If one cycle is short, call its length $m\le22$. The long cycle has period at most two, so $m\ge16$. If $3\nmid m$, the shift $16-10=6$ alone on the short cycle gives period at most two as well. The previous lcm argument still applies since both period bounds are $\gcd(m,2)=\gcd(n,2)$. If $3\mid m$, then $m=18$ or $21$. The former contributes multiples of three to every branch and the other 30-cycle contributes multiples of 15, which cannot sum to 16. The latter has a 27-cycle as partner, forced by odd length and period at most two to be monochromatic, exceeding branch capacity. For $h\le4$ the graph has at most 46 vertices, within the verified cubic bound at order 48. See [Ducoffe–Dumitru's small-order check](https://arxiv.org/html/2609.28594v1#S5).

The proof yields two direct tests. With two long cycles it suffices that $3MN>g(M+N)$, without restricting $h$. With any number of long cycles all of whose lengths share one odd prime divisor, each branch size would be divisible by that prime, so a power cycle is forced.

## Leaves partitioned into triangles

Let $h\ge2$ and partition the leaves arbitrarily into triples, adding a triangle on each triple. Let $Z$ have these triangles as vertices. Each bottom-level parent has two leaves as children. Add an edge of $Z$ between the triangles containing them. This gives a cubic multigraph on $2^H$ vertices, where $H=h-1$ is the common depth of those parents.

**Proposition.** If $Z$ is connected then the original graph always has a power cycle, with no height restriction. Allowing disconnected $Z$, a necessary condition for a counterexample is that every component be a strictly smaller simple cubic counterexample and

$$|V(Q)|\le3\cdot2^{\lfloor H/2\rfloor+6}-2\qquad\text{for every component }Q.$$

Thus if the number of components stays bounded as height grows, every sufficiently large height also forces a power cycle.

A loop gives a 4-cycle through the parent, both its leaves and the third member of their triangle. Parallel edges give an 8-cycle taking two steps through each parent and two in each triangle. Thus take $Z$ simple. For each simple $t$-cycle of $Z$, use two edges via the third vertex of every visited triangle and two edges through each corresponding parent. This gives a simple $4t$-cycle. If the original graph is a counterexample, each component of $Z$ is one as well.

Work in a component $Q$ of $Z$. Regard each edge as its corresponding parent. Let $a_0$ be the lowest common ancestor of these parents and $R$ their common distance from $a_0$, with $1\le R\le H$. Color the parents by their first tree edge from $a_0$, so at least two colors occur. Consider distinct successive adjacent edges $e_0,\ldots,e_k$ in $Q$, entering and leaving each internal edge at different ends, with all $k$ junctions distinct. Between the parents for $e_0,e_k$ there are simple paths realizing the full interval $[3k,4k]$. Use a parent–child edge at each end, two steps through each of the $k-1$ internal parents and one or two edges in each of the $k$ distinct triangles. If $2^j-2R\in[3k,4k]$, the end parents must have the same color, since otherwise their tree path of length $2R$ closes a $2^j$-cycle.

If this rule holds at some $k\le4$, any two edges $e,f$ at a vertex $v$ of $Q$ have equal colors. Proceed out the third edge so the $k$ junctions beginning with $v$ are distinct, then choose a final edge at the last junction. There are at most four junctions. When choosing a new one, at most two previously visited neighbors need be avoided. For the last edge avoid only the preceding edge and any edge returning to $v$. Its far end is no junction and may have appeared earlier. For $k=1$ the third edge is already the last. With $e,f$ as the two initial edges in separate applications, the final edge is the same, hence their colors agree. Connectivity would force the entire component monochromatic, a contradiction.

Two consecutive spacings also work. Suppose $3(k+1)\le2^j-2R\le4k$ and a geodesic from $v$ has length at least $k+1$. Use its first $k+1$ edges. The first and last edges have the same color at spacing $k$. Prepending any other edge at $v$ shows it also matches the last edge at spacing $k+1$. After its first step a geodesic from $v$ does not visit another neighbor of $v$, so both sequences admit the simple-path construction. In the absence of a power cycle some $v$ must have eccentricity at most $k$, or the whole component would again be monochromatic. A cubic graph has at most $3\cdot2^k-2$ vertices within distance $k$ of $v$.

Take the least power of two $p\ge2R+12$ and put $s=p-2R$. If $s=14$, the single spacing $k=4$ works. For $s=12,16$ or any even $s\ge18$, take $k=\lceil s/4\rceil$. Then $3(k+1)\le s\le4k$, directly by rounding for $s\ge21$ and by substitution for the smaller values. Since $p<4R+24$ and $s$ is even, $k\le\lfloor R/2\rfloor+6$. Substituting $R\le H$ proves the component bound.

Finally suppose $Z$ is connected. Here $Q=Z$, $R=H$, and every eccentricity is at least $H-1$ because $3\cdot2^{H-2}-2<2^H$. For $H\ge15$, $k\le\lfloor H/2\rfloor+6\le H-2$, so consecutive spacings give a contradiction, with $s=14$ already handled separately. At $H=1$ the graph $Z$ cannot be simple cubic. For $H=2,3,4,5,6,8,9,10,11$ take respectively single spacings $k=1,3,2,2,1,4,4,3,3$. Each interval $[2H+3k,2H+4k]$ contains a power of two. For $H=7,12,13,14$ take respectively $(k,p)=(5,32),(10,64),(10,64),(9,64)$. Each satisfies the consecutive-spacing condition and $k\le H-2$. At $h=1$ the original graph is $K_4$. This covers all heights.

## Relation to earlier methods

Sudakov and Verstraëte close paths between branches using equal-depth tree paths in a breadth-first tree, combining them with a chorded cycle to obtain consecutive even lengths. In a cubic graph, consider adjacent layers where the nearer layer does not contain the root. Keeping only edges between these layers, each vertex of the nearer layer already has at least one parent edge, so at most two edges go to the farther layer. A chorded cycle of crossing edges is therefore impossible, since the nearer end of the chord would need three crossing edges. The arithmetic test above can start from a chordless cycle. If the cycle alternates between adjacent layers, mark the vertices nearer the root and take $w=2$. See [Sudakov–Verstraëte, Cycle lengths in sparse graphs, §2](https://www.ias.edu/sites/default/files/math/csdm/05-06/bsudakov_cycle_lengths_in_sparse_graphs.pdf).

A classical Halin graph connects the leaves in the exterior order of a plane tree. Stronger near-pancyclicity results are known for these graphs. The equal-depth result above allows arbitrary order but requires more of the tree shape. It remains unclear whether every graph of minimum degree three contains a subgraph to which this method applies. See [Bondy–Lovász, Lengths of cycles in Halin graphs](https://onlinelibrary.wiley.com/doi/10.1002/jgt.3190090311).

## Limitations on the 370-vertex example

Reconstruct the graph from the [370-vertex edge list](../../computations/erdos64_370_edges.txt) and take each of the 370 vertices in turn as the root of a breadth-first search. Group each undirected edge $xy$ by its unordered pair of depths $(d(x),d(y))$ and use a disjoint-set structure to test for cycles independently in each group. For every root and every pair of adjacent layers, the crossing edges form a forest. Same-layer edges have maximum degree two, so their cycles can be extracted componentwise. Counting occurrences separately for different roots gives 91 triangles, 50 pentagons and 28 nine-cycles, all at depth 17, 18 or 19. For 238 roots neither check found a cycle.

Thus even though the 370-vertex graph has a 64-cycle, neither type of breadth-first layer can witness 64 via the leaf-cycle method at any root. The resulting length is at most $2\cdot19+9-1=46$, and the graph already excludes all power cycle lengths through 32. Extending this proof would require at least a combination of multiple layers or a different choice of tree.

## Why three bases of girth 14 cannot be used directly for $f(6)$

In a construction using only $H_{15}$, let $C$ be a base 14-cycle and $a(C)$ the number of its vertices whose $u$-edge points along the cycle. The expansion lengths run through every integer from $84-2a(C)$ to $210$, so avoiding 64 requires $a(C)\le9$. Summing over the 14-cycles permits the use of Garcia's Lemma 5.2. These counts use the original graph6 data of the House of Graphs and `check_g14_obstruction.py` in the computational archive. [Garcia's paper](https://arxiv.org/html/2609.04686v1#S5) · [Base graph data](https://houseofgraphs.org/meta-directory/cages)

| Base order | 14-cycles | Sum over vertices of the minimum 14-cycle frequency on the three incident edges | Allowed total |
|---:|---:|---:|---:|
|372|2304|21120|20736|
|384|2832|26112|25488|
|544|3264|29376|29376|

The first two rows already contradict the bound. The third is the bipartite double cover of Hoare's 272-vertex graph. Equality forces every vertex to choose an edge of minimum 14-cycle frequency and exactly five $u$-edges on each 14-cycle to point off it. There are exactly two eligible neighbors at every vertex, so one bit encodes the choice. Reducing each 14-cycle's off-cycle count modulo two gives a linear equation. The verifier produces three specific equations whose exclusive-or sum is $0=1$. Thus every orientation choice on this 544-vertex graph fails as well.

The 13-cycles of Hoare's graph span its entire 137-dimensional binary cycle space. A double cover is encoded by a bit per edge. A 13-cycle disappears as a 13-cycle in the cover exactly when the sum of its bits is odd. Assigning one to every edge gives the bipartite double cover. Any other labeling eliminating all 13-cycles differs from all ones by a function vanishing on the entire cycle space. Hence the labelings differ only by interchanging sheets at individual vertices. The 544-vertex test thus covers **all double covers of this 272-vertex base having girth at least 14**. Mixtures with smaller pieces and exclusion of just five exact lengths need separate analysis.

## A spectral criterion at large girth

Let a connected simple cubic graph have order $n$ and girth $g$. Take $t=2^k,\ k\ge2$ and put $s=2^{t/2}$. If $t<2g$ and $n\le s/2+1$, the graph has a simple cycle of length exactly $t$. For bipartite graphs the order condition relaxes to $n\le s+2$. For example at $g\ge17$ every cubic graph on at most 32,768 vertices and every cubic bipartite graph on at most 65,538 vertices contains a 32-cycle. A cubic graph has even order.

Use directed edges as states and write $P$ for the nonbacktracking matrix. A transition from $(u,v)$ to $(v,w)$ requires $w\ne u$. The trace $\operatorname{tr}(P^t)$ counts closed walks with a marked initial directed edge and no immediate reversal, including at closure. If such a walk repeats a vertex beyond the closing pair, split it there into two positive-length closed walks. Each has no internal reversal in its linear order, including the segment crossing the original start. A shortest interval between repeated vertices in either segment gives a simple cycle. An interval of one would be a loop and an interval of two would immediately reverse at its midpoint. Thus each segment has length at least $g$, contradicting $t<2g$. A positive trace at this length therefore guarantees a simple $t$-cycle.

The cubic Ihara–Bass formula gives the eigenvalues of $P$. There are $n/2$ additional roots each of $+1,-1$, and each adjacency eigenvalue $\lambda$ contributes the two roots of $z^2-\lambda z+2=0$. Trace is computed with algebraic multiplicities and does not require diagonalizability. The roots for $\lambda=3$ contribute $s^2+1$. The sum of the $t$th powers of each other root pair is at least $-2s$, since real roots have nonnegative even powers and nonreal roots are conjugates of modulus $\sqrt 2$. Hence

$$\operatorname{tr}(P^t)\ge s^2+1+n-2(n-1)s=(s+1)^2-n(2s-1).$$

For $n\le s/2+1$ this is strictly positive. In the connected bipartite case $\lambda=-3$ supplies another $s^2+1$, giving the lower bound $2(s+1)^2-n(2s-1)$, strictly positive for $n\le s+2$. See the [regular Ihara–Bass formula and closed-walk count](https://drops.dagstuhl.de/storage/00lipics/lipics-vol093-fsttcs2017/LIPIcs.FSTTCS.2017.46/LIPIcs.FSTTCS.2017.46.pdf).

Without a girth hypothesis a nonsimple closed walk of power-of-two length can reuse vertices. In a graph without simple power cycles, any cyclically nonbacktracking closed walk of that length must have edge support of cycle rank at least two. Its support is connected and has no degree-one vertices. With cycle rank one every vertex would have degree two, so the walk would simply repeat one cycle. But a power of two cannot be divisible by a cycle length that is not a power of two.

### Replacing girth by the positions of two cycles

For a finite simple subcubic graph $G$ define $b(G)$ as the least cost among the following subgraphs, or $+\infty$ if neither occurs.

* A theta of three internally vertex-disjoint paths with common ends. For lengths $a,b,c$ its cost is $a+b+c+\min(a,b,c)$.
* Two vertex-disjoint simple cycles joined by a path meeting them only at its ends. For cycle lengths $a,b$ and path length $d$ the cost is $a+b+2d$.

Then $b(G)$ is **exactly** the minimum length of a cyclically nonbacktracking closed walk whose support has cycle rank at least two. Both types admit walks of the listed costs. In a theta alternate directions along a shortest path, the second path, the shortest path and the third path. In the second type go around both end cycles and traverse the connecting path in both directions.

Conversely consider any such closed walk $W$. Write $S$ for its edge support and $F$ for the edges traversed an odd number of times. The support is connected with no degree-one vertices. Closure gives even degrees in $F$, so by subcubicity $F$ is a union of vertex-disjoint cycles.

* If $F$ has at least two cycles, choose the nearest pair in $S$. The interior of a shortest connecting path avoids all of $F$, so each path edge is traversed at least twice. The two cycles and path have cost at most $|W|$.
* If $F$ consists of one cycle $C$ and $S-E(C)$ contains a cycle $C'$, then $C'$ and $C$ are vertex-disjoint since they are edge-disjoint and $S$ is subcubic. Their shortest connecting path lies outside $F$, each edge used at least twice. If $S-E(C)$ is a forest, it has a path $P$ with ends on $C$ and interior off $C$. Indeed a tree component with edges exists since $S$ has cycle rank at least two, and all its leaves lie on $C$, or they would have degree one in $S$. Take consecutive occurrences of vertices of $C$ on a path between two leaves. The path $P$ and the two arcs of $C$ form a theta of cost at most $|C|+2|P|\le |W|$.
* If $F$ is empty, every support edge is used at least twice. Take a cycle $C$ in $S$. If $S-E(C)$ contains a cycle, take the two cycles and a connecting path. Otherwise take a theta as above. Either subgraph has cost at most twice its edge count and thus at most $|W|$.

Consequently under the same spectral order bounds as above, $t<b(G)$ in a cubic graph gives a simple cycle of length dividing $t$. Since $t$ is a power of two, so is that length. If shorter power cycles are excluded the length is exactly $t$. In particular, if the two shortest simple cycles with **distinct edge sets** have lengths $g_1\le g_2$, then $b(G)\ge g_1+g_2$. The cost of a theta equals the sum of its two shortest cycle lengths, and for joined cycles the cost includes twice the connecting distance as well. Thus $t<g_1+g_2$ can replace $t<2g_1$. This permits one cycle of nonpower length shorter than $t/2$. In general cubic graphs two-cycle subgraphs can have low cost, and positive trace alone still does not prove that a closed walk is simple.

For example take a 15-cycle and for each vertex prepare a copy of a cubic graph of order 2,048 and girth 17. Subdivide any edge of each copy and bridge the subdivision vertex to the corresponding vertex of the 15-cycle. The result is cubic of order $15(2048+2)=30750$. Each cycle is the central 15-cycle or a cycle of length at least 17 in one copy. A two-cycle subgraph involving the central cycle must use a bridge and costs at least $15+17+2=34$. All others cost at least $17+17=34$. For $t=32$ the order satisfies the spectral bound and $t<b(G)$, forcing a 32-cycle. The old condition $t<2g$ fails here. See the [existence of the 2,048-vertex graph](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i3p48).

### Edge avoidance from the spectral bound

Put $K=s/2+1$, or $K=s+2$ for a bipartite graph. If $t<2g$ and $2n\le K$, for each edge set $D$ there is a simple $t$-cycle meeting $D$ in an even number of edges. Double each vertex and switch sheets across the edges of $D$, preserving sheets on the other edges, to obtain a cubic double cover. If disconnected, use any component. The spectral bound gives a cyclically nonbacktracking closed walk of length $t$. Its projection is still cyclically nonbacktracking and is simple by $t<2g$. Closure in the cover forces an even number of sheet changes.

This also gives an odd number of distinct $t$-cycles whose binary edge indicators sum to zero. Indeed if $M$ has all cycle indicators as rows, the preceding result says $Mx=\mathbf1$ is insoluble. Binary linear algebra gives $y$ with $y^{\mathsf T}M=0$ and $y^{\mathsf T}\mathbf1=1$. Also if $2^r n\le K$, a $t$-cycle survives deletion of any $r$ edges. Use $2^r$ sheets indexed by $r$ independent bits. Flip the dedicated bit when traversing each designated edge and leave the sheet unchanged otherwise. The projected cycle is simple, so it cannot use a specified edge a positive even number of times and therefore avoids them all.

A direct count gives a numerical lower bound as well. Put $h=\lfloor(g-1)/2\rfloor$ and assume $g\le t<2g$. Fix a directed edge and follow a $t$-cycle from it for $t-1-h$ of the remaining $t-1$ steps, with at most two choices per step. Two distinct simple completions of length $h$ would together contain a cycle of length at most $2h<g$, a contradiction. Hence each undirected edge belongs to at most $2^{t-1-h}$ cycles of length $t$. The trace is at least $(s+1)^2-n(2s-1)$, and each $t$-cycle contributes $2t$. Every edge set meeting all $t$-cycles thus has size at least

$$\left\lceil\frac{(s+1)^2-n(2s-1)}{t\,2^{t-h}}\right\rceil.$$

For example with $n=2048,g=17,t=32$ the bound is eight, so deletion of any seven edges still leaves a 32-cycle. In particular no single edge deletion in such a graph can eliminate every power cycle.

**Programs and inputs**
[`check_g14_obstruction.py`](../../computations/check_g14_obstruction.py)
