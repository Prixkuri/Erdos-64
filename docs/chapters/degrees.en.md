# §§6.67–6.78 · Degree bounds, hubs and 2-factors

[中文](degrees.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§6.55–6.66](sparsity.en.md) · [§§6.79–6.88 →](networks.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

<a id="sec-6-67"></a>

## 6.67. Maximum degree and triangles without 4- and 8-cycles

Let $G$ have order $n$, minimum degree at least three and no 4- or 8-cycle. For any vertex $v$ write $d$ for its degree and $t$ for the number of triangles through it. Then
$$
4d-4t\le n-1,\qquad 3d+2t\le n-1.
$$
Eliminating $t$ gives $10d\le3(n-1)$. If $v$ lies on no triangle or every incident edge lies on a triangle, then $4d\le n-1$. The edges inside $N(v)$ form a matching. Group the two exits of each remaining neighbor. When two groups compete for a vertex, exhibiting two internally disjoint paths of length four rules out the configuration. [Groups, closing paths and the degree bound](../notes/eg64-maximum-degree-from-four-and-eight.zh.md)

<a id="sec-6-68"></a>

## 6.68. Degree sums on small vertex sets and power cycle length

For each $\varepsilon>0$ there are $K,\eta>0$ with the following property for sufficiently large graphs of minimum degree at least three. Let $1\le|X|\le\eta n$, let $s$ be the degree sum on $X$ and let $b$ be the matching number of the graph induced by its external neighborhood. If
$$
s>\min\{(n-2b)/3,\ n/4+b\}+\varepsilon n ,
$$
then the graph contains a power cycle of length at most $K|X|$. In particular $(3/10+\varepsilon)n$ suffices as a threshold. For $X$ on one side of a bipartite graph the threshold is $(1/4+\varepsilon)n$. Sparsify while keeping a maximum matching, apply the Liu–Montgomery average degree theorem to endpoint graphs of paths of lengths two, four and eight, then identify the endpoint set and apply the two triangle bounds of §6.67.

Let $a_h$ be the supremum of $d(v)/(n-1)$ under minimum degree at least three and exclusion of $4,8,\ldots,2^h$. The same method identifies $a_*=\lim_{h\to\infty}a_h$ with the supremum of limiting upper degree sums divided by $n$ over nonempty $o(n)$-sets $X$ for which the shortest power cycle length divided by $|X|$ tends to infinity. Proving this limit zero would imply the conjecture. [Quantitative estimates and limits](../notes/eg64-small-sets-and-short-power-cycles.zh.md) · [Liu–Montgomery](https://arxiv.org/abs/2010.15802)

<a id="sec-6-69"></a>

## 6.69. Maximum degree excluding just lengths four, eight and sixteen

In any finite simple graph of order $n$ and minimum degree at least three avoiding 4-, 8- and 16-cycles, every degree $d$ satisfies $191d\le57(n-1)$. This gives $a_4\le57/191$. Near equality in the count excluding only 4- and 8-cycles, many eight-edge paths have midpoints at ends of the first-layer matching. Two such midpoints can be joined in three steps. If one path meets a third at an endpoint, segments of lengths two, eight, three and three can be assembled into a cycle on sixteen distinct vertices. There is also a variational formula for rooted blocks. Let $L_h$ be the least number of nonroot vertices of a connected admissible rooted graph with positive root degree and no deficit off the root. Each nonroot degree-two vertex of a 2-connected rooted block costs exactly $L_h$ additional vertices. The formula allows large blocks with root degree tending to infinity. [16-cycles and the coefficient](../notes/eg64-maximum-degree-from-eight-step-paths.zh.md) · [Rooted blocks and separators](../notes/eg64-root-degree-and-block-costs.zh.md)

<a id="sec-6-70"></a>

## 6.70. Two-terminal path lengths after hub deletion

Let $H$ be a connected finite simple graph that becomes 2-connected on adding an artificial edge $st$. Suppose $H$ has no 4- or 8-cycle and no two nonterminal degree-two vertices have a common neighbor. Either $H$ is an $s,t$-path of at most three edges or the gcd of differences of simple $s,t$-path lengths equals two for bipartite $H$ and one otherwise. This applies to networks attached only at their terminals after a common hub is removed. Suppose that on deleting the hub the remaining graph is a cyclic sequence of these networks, with a positive fraction of all vertices being hub neighbors in networks of bounded size. For sufficiently large order, a bounded-length power cycle is forced even if the other networks are arbitrarily large. For a fixed template of repeated finite pieces with many ports one can also decide whether its tree expansion already contains a power cycle through the hub. [Divisors and nonperiodic sequences](../notes/eg64-terminal-paths-after-deleting-a-hub.zh.md) · [Template decision procedure](../notes/eg64-power-cycles-over-a-tree-of-finite-pieces.zh.md)

<a id="sec-6-71"></a>

## 6.71. Degree sums under the 16-cycle constraint

Let $G$ be a finite simple graph of order $n$ and minimum degree at least three. Avoiding lengths 4, 8 and 16 implies **$24\Delta(G)\le7(n-1)$**. For a vertex of degree $d$ on $t$ triangles one also has $26d\le7(n-1)+10t$ and $18d\le5(n-1)+4t$. Thus $a_*\le a_4\le7/24$ in §6.68. For sufficiently small sets $X$, a degree sum above $(7/24+\varepsilon)n$ forces a power cycle of length at most $K(\varepsilon)|X|$. The proof requires no treewidth bound, planarity or counterexample minimality. [Marked centers and 16-cycles](../notes/eg64-maximum-degree-from-eight-step-paths.zh.md) · [Thresholds for small sets](../notes/eg64-small-sets-and-short-power-cycles.zh.md)

<a id="sec-6-72"></a>

## 6.72. A common hub and covers of finite pieces

Fix a connected finite base with a cycle, with finite pieces and at least one mark specified by its vertices. In a cover of the base, replace vertices by actual pieces and connect corresponding ports. Add a common hub adjacent to every mark. Suppose that doing this on the universal covering tree gives no power cycle and that every nonhub vertex has degree at least three. Either of the following conditions yields a finite counterexample. In each piece the union of simple paths between ports is a tree, or the gcd of weighted nonbacktracking closed walk lengths is not a power of two of size at least sixteen. First identify endpoints in hanging branches to obtain paths of power length from each degree-two core vertex to the hub. Then bound how many such vertices can occur consecutively on a periodically repeatable passage.

In the remaining case of period $d\ge16$, each cyclic 2-connected block of a piece core contains two internally disjoint chains with common ends and equal length less than $d/2$ that is not a power of two. For $d=16$ both chains must have length three in the remaining case. The four internal vertices return to the hub by four-edge paths through separate hanging branches. No concrete template passing the test was found. If the 2-core of the base is a cycle, one can further decide whether some finite number of sheets gives a counterexample. If the base has cycle rank at least two, a finite connected cover can only preserve or double the nonbacktracking period. [Degree-two chains and period eight](../notes/eg64-dyadic-hub-paths-in-template-cores.en.md) · [Period sixteen](../notes/eg64-period-sixteen-two-six-cycle-patterns.zh.md) · [Cyclic bases](../notes/eg64-power-cycles-over-a-tree-of-finite-pieces.zh.md) · [Doubling and the unique double cover](../notes/eg64-periods-in-covers-of-finite-pieces.zh.md)

<a id="sec-6-73"></a>

## 6.73. Closing adjacent branches at period sixteen

Use the templates of §6.72. If the tree expansion has no power cycle, nonhub vertices have degree at least three and the weighted nonbacktracking period is sixteen, the finite pieces yield a finite counterexample of minimum degree at least three. On one of the two remaining three-edge chains keep the hanging branches at adjacent internal vertices together with the edge joining these vertices. Connect one attachment vertex directly to the hub. At most one vertex can still have degree two. A new cycle length comes from a path in one branch plus one or two. Combining this with the previous single- and double-branch constraints excludes every remaining residue configuration. Both a standard-library enumeration and an independent Boolean constraint check were run. Thus if the general conjecture holds, a template passing the test must have a cyclic piece core and period a power of two at least 32. No passing template is known here. [Four branches](../notes/eg64-period-sixteen-four-hanging-branches.zh.md) · [Enumeration](../../computations/verify_period_sixteen_four_branches.py) · [Independent constraints](../../computations/audit_period_sixteen_four_branches.py)

<a id="sec-6-74"></a>

## 6.74. Three components at a separating pair and odd cycles at larger separators

In a minimum-order counterexample, if deleting two vertices leaves exactly three components, at least one of the two has degree three and three disjoint odd cycles avoid that vertex simultaneously. If all three components touch both poles, at least two have just two outgoing edges, one to each pole. Extra edges of the third can go to only one pole. Take any two components, exchange the ends of one if necessary and merge the poles. Every length of a cycle crossing between them already occurred in the original graph. Raising both poles to degree at least three would therefore give a smaller counterexample. Every parallel skeleton in the SPQR decomposition of a 2-connected block has exactly three edges. Joining three low-degree port pieces cyclically also forces several shifts of sums of two or three terminal path lengths. [Attachments, disjoint odd cycles and path spectra](../notes/eg64-three-components-at-a-two-cut.zh.md)

Suppose a minimum-order counterexample is 3-connected. Delete a set $X$ of $k$ vertices of degrees at least five, leaving $c\ge2$ components. Assign each component to a different adjacent separator vertex, leaving a set $U$ of $k-c$ unmatched vertices. Let $\nu$ be the maximum number of disjoint odd cycles avoiding $U$. Then $2(c-\nu)_++2|E(G[X])|\le\sum_{u\in U}d_G(u)$. In particular, when $c=k$ the separator is independent and the graph has $k$ disjoint odd cycles. Every vertex of the directed quotient then has two incoming and two outgoing arcs. Quotient cycles using only small shores lift by internally disjoint paths of power length, whose sum must still avoid powers of two. For arbitrary separators including vertices of degrees three and four, there is a weighted lower bound for any matching between roots and components. [Odd cycles and cut sizes](../notes/eg64-separator-degrees-and-three-shores.zh.md) · [Lifting quotient cycles](../notes/eg64-separator-degrees-and-three-shores.zh.md)

<a id="sec-6-75"></a>

## 6.75. Several paths of power length with common ends and arithmetic at large periods

Fix $c,x$ in a minimum-order counterexample of order $n$. Take $m$ two-edge paths $ct_iu_i$ sharing only $c$. At each $t_i,u_i$ suppose there is a private subgraph joining it to $x$, with all internal degrees at least three within the subgraph. A single edge is allowed. The private subgraphs share only $x$ and avoid all other core vertices. Then $n\ge2^{m+1}-1$. All but at most one direction give actual $c,x$-paths of power length. These lengths must be distinct and each path misses at least one vertex in its own direction. In a periodic template with the same configuration, if every pair of branches can enter the same periodic traversal in opposite directions, period $d=2^h$ allows at most $h$ branches. [Two-step closure and order bound](../notes/eg64-dyadic-hub-paths-from-two-steps-on-a-branch.en.md)

Fix finitely many attachment points, traversal coordinates and finite sets of positive arc lengths between them. Consider only avoidance of power lengths for those arcs, congruences across periods, adjacent closures and cyclic gluing of arbitrarily many two-terminal pieces. Finite integer spectra can meet these necessary conditions simultaneously for all sufficiently large power-of-two periods. The construction covers mixed multiplicities and every shift $0,\ldots,m+1$. Excluding all large periods therefore needs more information, such as how terminal paths intersect within one hanging branch. No graph with these spectra is supplied by the arithmetic construction. [Construction and uniform threshold](../notes/eg64-numerical-limits-of-hub-branch-closures.zh.md)

<a id="sec-6-76"></a>

## 6.76. Prescribed paths away from a vertex meeting every odd cycle

Suppose $G$ is a minimum-order counterexample and $H=G-z$ is bipartite. Every three-edge simple path of $H$ occurs unchanged in a simple odd cycle through $z$ whose two neighbors at $z$ have original degree three. Every two-edge simple path lies both on such an odd cycle and on a simple even cycle through $z$. On the even cycle, either color class can be prescribed for the two originally cubic neighbors at $z$. After further deletion of any two or fewer vertices of $H$, every surviving edge of $G$ whose ends still have degree at least two lies on a simple odd cycle. This last claim allows neighbors of $z$ of any original degree.

There is an exact separator criterion. Fix one color. Three specified vertices fail to link by disjoint paths to the originally cubic neighbors of $z$ of that color exactly when they are a cubic neighbor of $z$ of the opposite color together with its two neighbors in $H$. With all originally cubic neighbors of $z$ as targets, the only four-start obstruction is a nontarget vertex of degree three in $H$ and its three neighbors there. Integral flow with endpoint color quotas gives either $2+1$ or $1+2$ for any three starts, and every mixed quota for four starts outside that obstruction. The paths in each selection are simultaneously vertex-disjoint. [Separator criterion, flows and prescribed paths](../notes/eg64-prescribed-paths-to-cubic-neighbors-of-an-apex.zh.md)

<a id="sec-6-77"></a>

## 6.77. Shortening many prescribed two-edge paths at once

In a minimum-order counterexample take $m$ paths $a_i b_i c_i$ with cubic middle vertices and nonadjacent ends. The triples are pairwise disjoint with no edges between triples. The third neighbor of each middle vertex must retain degree at least three after removal of all middle vertices. Assign each path an even cycle and another cycle containing the path, with all $2m$ cycles distinct. For one prescribed turn the second cycle can be required odd. Each assigned cycle $C$ exceeds the largest power of two below its length by at most $2|I(C)|$, where $I(C)$ indexes the prescribed turns traversed in full. For one turn the two lengths can be taken to be a power of two plus two and a power of two plus one.

At each turn keep the path, replace it by one edge or identify its endpoints. Every nonzero shortening gives a smaller graph. After lifting a power cycle, the positive gap is the sum of shortenings at the turns it uses. Complete turns are at least four steps apart, so each original cycle corresponds to a unique power below it. The Alon–Füredi grid covering theorem and Hall's theorem give distinct representatives. If $G-z$ is bipartite, all originally cubic neighbors of $z$ in either one color class may serve as middle vertices simultaneously. For a general high vertex its cubic neighbors supply a suitable set or many disjoint triangles. [Reduction, grid covering and extraction](../notes/eg64-shortening-many-two-edge-paths.zh.md) · [Alon–Füredi](https://web.math.princeton.edu/~nalon/PDFS/Publications/Covering%20the%20cube%20by%20affine%20hyperplanes.pdf#page=2)

<a id="sec-6-78"></a>

## 6.78. Length variation with a shared arc and 2-factors at a 3-cut

Let $G$ be a minimum-order counterexample with $H=G-z$ bipartite. For every $c$-cycle of $H$, two simple even cycles through $z$ retain the same nonempty arc of the original cycle and the same edge from $z$ to an originally cubic neighbor, while differing in length by at least $\lceil c/3\rceil$. For a prescribed edge of the original cycle one can retain that edge on two simple cycles of different lengths and the same parity. The parity may depend on the edge and the connections. Both conclusions use a single selection of disjoint connecting paths. [Arc comparison and residues modulo four](../notes/eg64-lengths-of-apex-cycles-sharing-a-rim-arc.zh.md)

Suppose $G$ has no two disjoint odd cycles and a three-vertex deletion leaves three components each adjacent to all three separator vertices. The unique transversal vertex $z$ lies in the separator. Of the other roots one has degree three and the other degree at most four. If those two roots have the same color in $H$, both have degree three. If they have opposite colors, each component has equally many vertices of the two colors. Compare parities of spanning 2-factor counts after the deletion of $z$. If two shores each supply two neighbors to the other root, the three-candidate-edge condition forces a corresponding two-by-two matrix to have full rank, yet independent choices in the two shores give rank at most one. [Degrees and the parity matrix](../notes/eg64-apex-three-shore-factor-parity.en.md)
