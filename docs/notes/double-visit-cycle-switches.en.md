# Keeping a single simple cycle through pieces visited twice

[中文原文](double-visit-cycle-switches.zh.md) · [Catalogue](../library.en.md#n028) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $C$ be a simple cycle in a finite simple graph $G$. It passes through $r\ge1$ pairwise vertex-disjoint pieces with four distinct ports each, traversing two disjoint port-to-port paths in each piece. Allow two routings per piece, each using two vertex-disjoint simple paths covering all four ports. They induce different pairings of the ports, one being the original routing of $C$. The interiors of the pieces miss all retained exterior segments. Suppose the **total** path lengths of the two routings differ by the same integer $d>0$ at every piece. Choosing all shorter routings gives $L$ edges split into $a$ simple cycles. Choosing all longer routings gives $b$ simple cycles.

Put $R=r+2-a-b$. Then $R\ge0$ and, retaining all exterior segments, $G$ has a **single simple cycle** of each length

$$
L+d(a-1+2j), \qquad 0\le j\le\lfloor R/2\rfloor
$$

The largest possible number of long routings is exactly $r-b+1$, the smallest exactly $a-1$. The construction gives a testable matrix condition sufficient to realize every count between them. The pieces may be designated local subgraphs of a larger graph. Unused outer edges play no part in the pairings.

## Merging the all-short state using a spanning tree

Contract each four-port piece to a degree-four vertex and represent each retained exterior segment of $C$ between successive visits by an edge. The result is a 4-regular multigraph $K$ with loops and parallel edges allowed. The original routing of $C$ gives an Euler tour, so $K$ is connected. Each system of pairings partitions the edges into closed trails. Each expands to a simple cycle in $G$. Even if one trail uses all four ports of a piece, its two local paths are vertex-disjoint. The outer paths inherited from the simple cycle $C$ do not meet each other.

Form a graph on the $a$ circuits of the all-short state. Each piece whose two sections lie on different circuits joins those circuits by an edge. This graph is connected since $K$ is. Choose a spanning tree $T$ and switch its $a-1$ pieces to the longer routing. In any order, each switch joins two distinct current circuits, eventually giving an Euler tour $E$. A single pairing change alters the circuit count by at most one. Thus a single circuit needs at least $a-1$ switches from the all-short state. Reversing the argument from the all-long state gives at most $r-b+1$ long routings, attained by its own spanning tree.

Keep the routings on $T$ fixed and allow further switches to long only at the other $r-a+1$ pieces. Orient $E$ and record their two occurrences in cyclic order. Define a symmetric binary matrix $M$. An off-diagonal entry is one when the two pairs of occurrences interlace. A diagonal entry is one exactly when the long pairing pairs the two incoming half-edges together and the two outgoing half-edges together. All other entries are zero. For any set $W$ of remaining pieces, Traldi's circuit-nullity formula for undirected 4-regular graphs gives the circuit count after switching $W$ as

$$
1+\dim\ker M[W,W].
$$

Switching them all gives $b$ circuits, hence $\operatorname{rank}M=(r-a+1)-(b-1)=R$. [Traldi's extended Cohn–Lempel equality](https://arxiv.org/abs/0903.4405)

A symmetric binary matrix of rank $R$ has a nonsingular principal submatrix of each even order at most $R$. At rank at least two there must be a nonsingular two-by-two principal block. Otherwise every principal minor of order two vanishes, giving $M_{ij}=M_{ii}M_{jj}$ and rank at most one. Taking the Schur complement of this block leaves a symmetric matrix of rank two less. Iterate and reinsert the selected coordinates using the block determinant formula. If any diagonal entry of $M$ is one, eliminate that one-by-one block first and take each even order in the remainder to obtain every odd order at most $R$. Each nonsingular principal block gives a single simple cycle of the stated length.

If $K$ has girth at least five in the multigraph sense, excluding loops and parallel pairs, every state circuit uses at least five distinct base edges. Thus $a,b\le2r/5$ and $R\ge r/5+2$. This needs only that the degree-four skeleton for this traversal have no short cycles. One may use the measured $a,b$ directly even with short cycles.

## Application to pentagons with four ports

Suppose $C$ uses four exterior edges at each chosen pentagon, attached to distinct vertices, and uses only perimeter edges inside it. The four successive arc lengths between ports are $1,1,1,2$ up to rotation. Taking alternate arcs gives two pairings, each consisting of two disjoint paths, with total lengths two and three. Thus the theorem applies with $d=1$. Additional pentagons traversed just once can have their routes fixed independently. When one of them has two ports at distance two along the pentagon, replace its fixed two-step route by a three-step route. Each length given by the formula can then also be increased by one, producing an entire integer interval.

A power of two of suitable parity in the progression, or any power in the interval after the extra adjustment, gives an actual simple power cycle. A linear packing of short thetas in general does not yet ensure enough four-port pieces on a common cycle or locate this interval relative to the powers of two. The result coordinates pairing changes that could individually split a cycle when pieces are visited twice.

## Disjoint pentagons in 3-connected cubic graphs

Suppose $G$ is 3-connected, cubic and free of 4-cycles, with $m$ disjoint pentagons. Each pentagon is chordless. Mark one exterior edge at each, obtaining at least $m/2$ distinct marked edges. Put $\alpha=\log_3 2$. Apply the weighted long-cycle theorem of Feder, Motwani and Subi to the original graph with weight one on marked edges and zero elsewhere. Some cycle $C$ contains at least $(m/2)^\alpha$ marked edges. If the theorem is stated for positive weights, let the other weights decrease to zero and use finiteness of the cycle set. No 3-connectivity after contracting pentagons is required. [Weighted cubic theorem](https://doi.org/10.1137/S0097539701395486)

Thus $C$ crosses $t=\Omega(m^\alpha)$ distinct specified pentagons. At each it uses either two or four exterior edges. At least one of the following holds.

- With the exterior routing fixed, the lengths of single cycles contain an arithmetic progression of $\Omega(m^\alpha)$ terms and difference one, two or three.
- There are $\Omega(m^\alpha)$ pairwise vertex-disjoint simple cycles, each retaining some exterior edge of $C$ and using at most sixteen local sections through doubly visited pentagons. For a graph of order $n$ they can also all be taken to have length $O(n/m^\alpha)$.

If at least half the visits are single, choose between the shorter and longer arcs there, leaving the other pentagons unchanged. The differences are one or three, so retain the larger class. Otherwise $r\ge t/2$ pentagons are visited twice. If $R\ge r/2$, the even principal orders give the first outcome. If $R<r/2$, one of the all-short and all-long states has at least $r/4$ components. Together they use $2r$ local sections through the doubly visited pentagons and have total length at most $n$, since the expanded components are vertex-disjoint. At most $2r/17$ components use more than sixteen sections, leaving $\Omega(r)$ components. Discard the longer half by total length. Each component uses an edge of the degree-four skeleton and therefore an actual edge of $C$ between doubly visited pieces. Both outcomes apply in particular to $m=\Omega(n)$ disjoint pentagons.
