# The hexagon boundary of the thirteen-vertex defect piece

[中文原文](defect-thirteen-boundary.zh.md) · [Catalogue](../library.en.md#n021) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let $J$ be a finite simple subcubic graph with every edge on a hexagon and no cycle of length four, eight or sixteen. Its degree-two vertices are $0$ alone or the two vertices $0,d$. In the second case assume there is no simple $0,d$ path of length $1,3,5,7,15$. These are the conditions after deleting the only edge $0d$ of a cubic graph not covered by hexagons. Suppose $J$ contains the [thirteen-vertex piece $Q$](defect-thirteen-ports.en.md), with the numbering there and $0$ its internal bivalent vertex. We show that every hexagon crossing the boundary of $Q$ uses exactly one interface edge inside it and that both interfaces have an exterior hexagon.

**Position of the other defect.** For each $v=1,\ldots,12$, the lengths of simple $0,v$ paths in $Q$ include at least one of $1,3,5,7,15$. Thus the second bivalent vertex $d$ lies outside $Q$. The simple path lengths from each of the four ports to $0$ contain every integer in $[5,12]$. A shortest path from $d$ to $Q$ of length $s\in[1,10]$ would end at a port and have interior outside $Q$. Concatenation gives simple $0,d$ path lengths containing $[s+5,s+12]$. This includes seven for $s=1,2$ and fifteen for $3\le s\le10$, a contradiction. Thus $d$ lies in another component or at distance at least eleven from $Q$. In another piece of this type rooted at $d$ every vertex has internal distance at most five from the root. Such a piece is disjoint from $Q$ and the two pieces have distance at least six if connected.

**Inducedness.** Only the ports $9,10,11,12$ can receive new edges. Each nonadjacent pair has a three- or seven-edge path in $Q$, so no edge can join it. Each pair also has a six-edge path and thus cannot share an exterior neighbor. Hence $Q$ is induced and its crossing edges form a matching.

**Crossing hexagons.** A cycle crossing the matching at least four times needs at least two internal and two external steps, so has length at least eight. Thus a crossing hexagon crosses twice and has an internal path of one to three steps between ports. A one-step segment is exactly an interface edge. For two or three steps, an internal path longer by two between the same ports would give an 8-cycle by substitution. All internal simple path lengths are as follows, with both endpoints included in integer intervals.

| Port pair | Lengths |
|---|---|
| 9, 10 or 11, 12 | $1,5,6,8,9,10,11$ |
| 9, 11 or 10, 12 | $[3,12]$ |
| 9, 12 | $2,5,6,7,8,9,10,11$ |
| 10, 11 | $3,4,6,7,8,9,10,11$ |

Only two internal segments remain. The corresponding exterior path has distinct internal vertices all outside $Q$, so each row determines the augmented edge list up to relabeling new vertices.

| Internal segment | Exterior length | Ports off the exterior path ends | Hexagon completions starting on each such port's third edge |
|---|---:|---|---|
| $9,8,12$ | 4 | 10, 11 | 0, 0 |
| $10,6,7,11$ | 3 | 9, 12 | 0, 0 |

For the check, start at the port under consideration, forbidding its two old neighbors on the first step. Seek a simple path of five steps in total reaching either old neighbor, then return over the old edge. At each step enumerate existing vertices and a new vertex numbered at first appearance. Allow reuse of existing edges, rejecting additions only for exceeding degree three or producing a 4-, 8- or 16-cycle. Neither row has a solution. These ports have degree three in $J$, so the third edge must lie on a hexagon, excluding both exceptions. An exterior edge at an end of each interface does lie on a hexagon and the crossing property just proved forces that hexagon to use the entire interface.

**Five-step detours.** For interface $9,10$ use $9,8,5,3,6,10$, and for $12,11$ use $12,8,5,4,7,11$. Each five-edge path meets ports only at its ends. It can replace the interface edge of a cycle otherwise exterior to the piece, increasing the total length by four.

The [finite verifier](../../computations/verify_defect_thirteen_boundary.py) uses the original seventeen edges to compute path spectra, check both detours and recheck the four zero completion counts by simple-path extension.
