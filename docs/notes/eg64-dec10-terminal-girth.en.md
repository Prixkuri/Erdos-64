# How the difference in terminal path lengths constrains short cycles and girth

[中文原文](eg64-dec10-terminal-girth.zh.md) · [Catalogue](../library.en.md#n098) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Two published theorems give a computable restriction on two-terminal networks of arbitrary girth. We also use the short power-cycle packing theorem in this collection to identify vertex sets with small boundary that must contain many short thetas. The two arguments use different inputs.

Let $H$ be a connected finite simple graph on $N$ vertices. Distinct terminals $s,t$ have degree at least two each, all other vertices have degree at least three and $H+st$ is 2-connected. Let $a,b$ be the shortest and longest lengths of actual simple terminal paths and $q=b-a$. If $H$ has no power cycle and $b\le2a$, repeatedly joining this network in a ring suffices to give a counterexample to the conjecture. See the [two-terminal path reformulation of 1 December](https://isitsolved.com/journal/2612.00582/a-lean-formalization-of-iis-2611-00573-and-a-path-length). A critical network with $b=2a+1$ falls short of this condition.

## A quantitative bound without minimality or power-cycle exclusions

Let $g\ge3$ and let $Z$ be a set of actual edges such that $H-Z$ has no cycle shorter than $g$. For $|Z|\le N/2$,
$$
 \left(2-\frac{2|Z|}{N}\right)^{\lfloor(g-1)/2\rfloor}
       \le 4\mathrm e(g+1)(32q+81).
$$
In particular the actual girth $g_H$ of the network satisfies
$$
       q\ge\frac{1}{32}\left(\frac{2^{\lfloor(g_H-1)/2\rfloor}}
                          {4\mathrm e(g_H+1)}-81\right).
$$
For $b\le2a+1$ this gives $g_H\le 2\log_2(a+2)+O(\log\log(a+3))$. The order of a minimum counterexample need not be known. Constants can be read directly from the inequality.

**Proof.** Since $H+st$ is 2-connected every vertex belongs to an actual $s,t$ path. For example take a cycle there through the given vertex and the edge $st$ and remove the terminal edge. Thus the subgraph retaining just the vertices relevant to terminal paths in [Bezáková–Curticapean–Dell–Fomin, Theorem 3.6](https://fedorvf.github.io/articles/2019/2019a.pdf#page=6) is $H$ itself. Take $k=q+1$. There is no terminal path of length at least $a+k$, so $\operatorname{tw}(H)\le32(q+1)+46$. Adding an edge increases treewidth by at most one. In a tree decomposition add $s$ to the bags along the tree path from a bag containing $s$ to one containing $t$.

Take $r\ge\max(3,g)$ copies of $H-Z$. Join $t$ of each copy to $s$ of the next by an edge, forming a ring $R$. These added edges are the junctions between copies. A simple cycle crossing copies must use all $r$ junctions, so $R$ has girth at least $g$. Forest components of $R$ do no harm. Its average degree is at least $3-2|Z|/N\ge2$, so it contains a cycle. The degree estimate uses $2|E(H)|\ge3N-2$ and counts one new junction edge per copy.

To bound treewidth add the terminal edge in each copy. All junction and terminal edges form a $2r$-cycle in this supergraph. Start with a tree decomposition of width two of that cycle. At a bag containing both ends of each terminal edge attach the tree decomposition of that copy of $(H-Z)+st$ using a bag also containing its two ends. Different copies have no other intersections, so the decomposition is valid. Hence
$$
   \operatorname{tw}(R)\le\max(2,\operatorname{tw}(H+st))\le32q+79 .
$$
Applying the [Chandran–Subramanian lower bound for treewidth in terms of girth and average degree](https://pure.mpg.de/rest/items/item_1819205/component/file_3662353/content#page=4) with lower bounds $3-2|Z|/N$ on average degree and $g$ on girth gives the inequality. ∎

**Edge-disjoint packing.** Let $g$ be the least integer $g\ge3$ for which $(3/2)^{\lfloor(g-1)/2\rfloor}>4\mathrm e(g+1)(32q+81)$. We have $g=O(\log(q+2))$. There are more than $N/[4(g-1)]$ edge-disjoint cycles of length less than $g$ in $H$. A maximal edge-disjoint collection of such cycles has an edge set hitting every cycle shorter than $g$. Using at most $N/4$ edges contradicts the inequality. For vertex-disjointness, if $H$ has maximum degree $D$, all edges incident with the vertices of a maximal vertex-disjoint collection likewise hit every short cycle. Hence we can guarantee more than $N/[4D(g-1)]$ cycles. These are ordinary cycles, with no guarantee of power lengths.

## Recovering the earlier low-deficiency consequence by four copies

Here we use the [alternative between edge-disjoint power cycles of one length and small thetas of one type, including edge deletion](eg64-fixed-girth-short-power-packing.zh.md). We need the simultaneous deletion conclusion in its proof. There are absolute $c_0,M,C>0$ such that in a graph on $n$ vertices of minimum degree at least three, if after deleting at most $c_0n$ edges there is no power cycle of length at most $CF(n)$, then at most $c_0n$ vertices cannot meet every theta with at most $M$ edges. Here $F(n)=(\log_2(2n)(1+\log_2\log_2(2n)))^2$, and a theta is the union of three internally disjoint paths with common ends.

Let $J$ be any finite simple graph, possibly disconnected, of order $h$ and total deficiency $D(J)=\sum_v(3-d_J(v))_+$. Take four copies of $J$. On the four copies of each vertex $v$ supply the first $(3-d_J(v))_+$ of the three edge-disjoint perfect matchings of $K_4$. The resulting simple graph has minimum degree at least three, using just $2D(J)$ added edges. In the deletion version remove all the added edges. Thus if $D(J)\le 2c_0h$ and $J$ has no power cycle of length at most $CF(4h)$, the union of four copies has no set of $4c_0h$ or fewer vertices hitting all small thetas. If each copy admitted such a set of size at most $c_0h$, take one in each to get a contradiction. In one copy take a maximal vertex-disjoint family. Its union has more than $c_0h$ vertices. Each small theta has order at most $M$ and there are finitely many triples of arm lengths. Thus $J$ has $\Omega(h)$ vertex-disjoint small thetas with identical triples of arm lengths.

In a candidate counterexample $G$ without power cycles, if the number of edges leaving $S$ is at most $2c_0|S|$, the induced subgraph on $S$ satisfies this deficiency bound since each vertex's deficiency can be paid for by actual outgoing edges. Thus each such shore contains linearly many small thetas of the same type **within the shore**. The last section of the original argument already dealt directly with few low-degree vertices, requiring only few boundary vertices in the shore. The four-copy construction provides a different derivation and claims no stronger packing result. This consequence uses the packing theorem for sufficiently large orders, gives no numerical $c_0$ and does not establish that the thetas can be joined in a required order on a single cycle.
