# Deleting any prescribed edge in diameter three still leaves a 4- or 8-cycle

[中文原文](eg64-dec10-compact-shore.zh.md) · [Catalogue](../library.en.md#n076) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

All graphs are finite, simple and undirected, and all cycles are simple. Neither bipartiteness nor a minimum counterexample hypothesis is required.

**Theorem.** Let $H$ be a connected graph on at least three vertices in which every vertex except two prescribed distinct vertices $s,t$ has degree at least three. If the graph $F=H+st$ obtained by adding the terminal edge has diameter at most three, then $H$ contains a 4- or 8-cycle. The terminal edge may already exist and the specified vertices may have degree one.

**Edge deletion corollary.** In a graph $G$ of minimum degree at least three and diameter at most three, after any prescribed edge is deleted every connected component contains a 4- or 8-cycle. If the graph stays connected, take the deleted edge's ends as roots. If the edge was a bridge, each component has possible degree below three only at its old bridge endpoint, still has diameter at most three and has at least three vertices. Choose any other vertex of the component as second root. This strengthens the usual [diameter-three conclusion](https://github.com/aliuyar1234/verified-combinatorics/blob/53f9cc7a50b6ce0a482190250e4e9317190caa9e/05-erdos-gyarfas-cycles/lean/ErdosGyarfas/Solution.lean).

Avoiding two prescribed edges simultaneously cannot be guaranteed even when they have disjoint ends. In the triangular prism every 4-cycle is a rectangular face, using two of the three vertical edges. Deleting any two vertical edges hits all 4-cycles. The whole graph has just six vertices so no 8-cycle.

**Two-vertex cut corollary.** If $G$ is also 2-connected and deletion of $s,t$ gives $r\ge2$ components, there are at least $r$ edge-disjoint 4- or 8-cycles in $G$, one chosen from each component together with the poles. They all avoid any existing $st$. Indeed each component meets both poles. Use that component with the poles and actual incident edges as $H$, omitting $st$. Excursions outside this shore can be replaced by the added edge, so $\operatorname{diam}(H+st)\le\operatorname{diam}(G)$. Interior vertices retain every incident edge and different shores have disjoint edge sets.

## Reduction to six finite checks

First suppose both roots have degree at least two. Put $k=d_H(s,t)$ and start with a shortest path of length $k$. If $k\ge2$ this path and the virtual edge form an isometric cycle in $F$. A path between cycle vertices avoiding the virtual edge cannot beat the corresponding subpath of the original shortest path. If it uses the virtual edge, the parts entering and leaving that edge cannot beat their respective shortest path segments. Thus $\lfloor(k+1)/2\rfloor\le3$, so only $k=1,\ldots,6$ are needed.

Maintain a partial graph $J$ containing only actual host edges. Temporarily add $st$ for diameter tests. Forbidden cycles and actual terminal distances are tested without a virtual edge. Branch on any unmet requirement.

* If a pair is farther than three in the temporarily augmented graph, there is a shortest path of at most three steps in the augmented host. Enumerate lengths and internal vertices. An internal vertex can be an old vertex not yet on the path or a new one, numbering new vertices in path order. Add every edge of that path except the virtual edge to $J$.
* If all distance requirements hold but a vertex lacks the required actual degree, it has another neighbor, either an old nonneighbor or a new vertex. Require degree two at the roots and three elsewhere. For $k>1$ the virtual edge cannot supply degree.

A branch forming an actual 4- or 8-cycle or a terminal path shorter than $k$ cannot occur in the host. When enumerating shortest completions, skip paths with an existing shorter subpath. Choosing a requirement with the fewest surviving children changes only traversal order. If a host existed, the seed would embed and every unmet requirement would retain at least one embeddable child. All branches below close before reaching a graph meeting every requirement. No advance order or maximum degree bound is placed on the host.

| $k$ | Python closed states | JavaScript closed states | Largest order reached in JavaScript |
|---:|---:|---:|---:|
| 1 (actual edge) | 3,780 | 2,779 | 15 |
| 2 | 4,232 | 2,546 | 14 |
| 3 | 3,455 | 2,687 | 16 |
| 4 | 2,255 | 1,801 | 18 |
| 5 | 341 | 316 | 15 |
| 6 | 11 | 11 | 13 |

The [Python program](../../computations/verify_dec10_compact_shore.py) reuses [diameter-constrained extension](../../computations/diameter_cycles.py) and tests forbidden cycles only at new edges. The [independent JavaScript program](../../computations/crosscheck_dec10_compact_shore.mjs) searches directly for forbidden cycles in the actual edge graph and merges identical closed states. Reproduce with the following commands.

```powershell
python -B verify_dec10_compact_shore.py 1 2 3 4 5 6
node crosscheck_dec10_compact_shore.mjs 1 2 3 4 5 6
```

If a root has degree one, a cycle still exists in the graph. A tree with at least three vertices and a degree-three or higher vertex would have at least three leaves. Otherwise every degree is at most two, impossible at a nonroot. Delete a leaf root $s$ with neighbor $x$. If $x\ne t$, take $x,t$ as new roots. The new augmented graph is the simplification of the old one after contracting $sx$. If $x=t$, deleting the leaf preserves all other distances and we can choose any second root besides $t$. Both operations preserve the existing cycle, do not increase diameter and allow degree below three only at the two roots. The order decreases until both roots have degree at least two and the checks above apply.

This theorem does not guarantee a shore that reaches diameter three by adding one edge in every power-cycle-free candidate. The general conjecture remains unresolved.
