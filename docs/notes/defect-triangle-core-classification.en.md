# The thirteen-vertex piece at a triangular end of the only uncovered edge

[中文原文](defect-triangle-core-classification.zh.md) · [Catalogue](../library.en.md#n023) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Conditions.** Let $J$ be a simple subcubic graph in which every edge lies on a simple hexagon, with no cycle of length four, eight or sixteen. Apart from one or two designated bivalent vertices all vertices are cubic. With two designated vertices assume they have no simple path between them of length $1,3,5,7,15$. These are precisely the restrictions after deleting the only edge $e$ not on a hexagon in a cubic graph without 4-, 8- or 16-cycles. This also includes a bridge end with one bivalent vertex.

**Theorem.** If the designated vertex 0 lies on a triangle in $J$, it belongs to a unique induced thirteen-vertex piece $Q$. Its edges are

$$01,02,12,13,24,35,36,45,47,58,67,(6,10),(7,11),(8,9),(8,12),(9,10),(11,12).$$

Apart from root 0 the four ports are $9,10,11,12$ and the interface edges are $(9,10),(11,12)$. Every simple hexagon crossing the boundary of $Q$ uses exactly one interface edge inside $Q$. Each interface has such an exterior hexagon and an internal five-edge path avoiding all other ports.

## Two required exterior paths

Take $0,1,2$ as root triangle. With two designated vertices the other is not adjacent to 0, so 1 and 2 both have exterior neighbors, labeled 3 and 4. Coincidence or adjacency of these two would give a 4-cycle. The root set meets the rest only by edges $13,24$. A hexagon using any root triangle edge must use both edges and follow $1,2$ or $1,0,2$ in the root set. Covering all triangle edges requires exterior paths between 3 and 4 of both three and two steps, internally avoiding the root set. These paths may overlap.

Add the two-edge exterior path, then the three-edge path, taking each internal vertex to be an eligible existing exterior vertex or a new vertex numbered in order of discovery. Reject repetitions on a simple path, additions exceeding degree three and additions creating a 4-, 8- or 16-cycle. The three labeled initial states have orders $7,7,8$. The eight-vertex state adds $35,45,36,67,47$ to the triangle and two spokes, forming the initial patch of order eight.

For a current bivalent vertex $v\ne0$, if its attainable path lengths to 0 intersect $\{1,3,5,7,15\}$ it cannot be the second designated vertex. Its required third edge must be covered by a hexagon. Let $D_v$ be its two current neighbors. The hexagon starts on the third edge at $v$, goes through four distinct internal vertices to a member of $D_v$ and returns over the original edge. In enumerating this five-edge path the first edge cannot be either known edge, and 0 stays bivalent. Every earlier added edge belongs to a chosen witness hexagon, so a $v$ already cubic has its third edge covered and can be skipped.

* In the two seven-vertex states one obligation at original vertex 3 or 4 respectively leaves no legal completion.
* In the eight-vertex state, successive obligations at $5,6,7$ give labeled state counts $1,2,3,4$. The final four orders are $13,13,14,14$.
* In both fourteen-vertex states the subgraph induced by the bivalent vertices other than 0 has a two-edge path with unique center 12. A five-edge path joins it to 0, so it needs a third edge. No covering hexagon can be completed.
* Both thirteen-vertex states are isomorphic to the displayed $Q$ fixing 0. The check explicitly allows swapping $1,2$ together with $3,4$ and $6,7$, and enumerates permutations of the remaining five labels.

For each vertex actually required to acquire a third edge the check tests the path-length constraint to 0. It thus avoids treating the other designated vertex as cubic.

## Boundary and uniqueness of $Q$

Every port of $Q$ has an internal five-edge path to 0, so all four are cubic in $J$. Two ports that do not form an interface always have an internal three- or seven-edge path and cannot be joined by a further edge. Every pair also has a six-edge path, so their exterior neighbors are distinct. Nonport degrees are already fixed, making $Q$ induced with its outgoing edges a matching. A simple cycle crossing the boundary four times has length at least eight. A crossing hexagon uses two boundary edges and an internal segment of length one, two or three.

A one-edge segment is necessarily an interface. If another internal segment can be lengthened by two at the same ports, this changes the crossing hexagon to an 8-cycle. Enumerating internal simple path lengths in $Q$ leaves two candidates, a two-edge segment between $9,12$ and a three-edge segment between $10,11$. Complete the former with a four-edge exterior path and the latter with a three-edge exterior path, with distinct internal vertices all outside $Q$. For the first require a hexagon through the third edge of port 10 and for the second do the same at port 9. Neither has a legal completion, and the counts at the other ports 11 or 12 are zero as well. Thus a crossing hexagon uses just one interface edge. Every port's exterior edge lies on a hexagon, so each interface has an exterior hexagon. The specified internal paths are $9,8,5,3,6,10$ and $12,8,5,4,7,11$, with no port among the four internal vertices of either.

The first chosen hexagons use root triangle edges. The other witnesses use the third edges at $5,6,7$ in the eight-vertex patch. Given an existing $Q$, every hexagon using a root triangle edge lies inside $Q$, because a crossing hexagon uses just one interface there. The edge list of $Q$ gives unique paths of two and three steps from 3 to 4 avoiding the root set, respectively $3,5,4$ and $3,6,7,4$. This fixes the eight-vertex patch. The third edges of $5,6,7$ are noninterface edges of $Q$, so their witness hexagons also cannot leave $Q$. Every second admissible construction therefore lies inside the existing $Q$ and has the same vertex and edge counts. The cores are equal. Only the root triangle occurs in $Q$. A triangle cannot cross the boundary matching since both the internal and exterior segments require at least one step.

The [finite verifier](../../computations/verify_defect_triangle_core.py) uses edge-by-edge path extension to check the initial states and layer sizes, bivalent port completions, rooted isomorphisms, spectra and detours avoiding other ports. Adding the final boundary witness needs at most $13+3+4=20$ vertex labels. Run

```powershell
python -B verify_defect_triangle_core.py
```

This finite search can be replayed in Python 3 and has no Lean formalization here. For gluing lengths with $Q$ as a two-interface base vertex see the [port matrix of the thirteen-vertex piece](defect-thirteen-ports.en.md).
