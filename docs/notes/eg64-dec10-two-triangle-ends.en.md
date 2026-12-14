# Forbidden marked paths in two triangles joined by a path

[中文原文](eg64-dec10-two-triangle-ends.zh.md) · [Catalogue](../library.en.md#n107) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Under the necessary conditions for [components of largest orbits](eg64-dec10-largest-orbits.en.md), every leaf has both marks $F,D$ and each degree-two vertex has at least one mark. Simple paths of lengths $1,3,7,\ldots$ between distinct $F$ vertices and $2,6,14,\ldots$ between distinct $D$ vertices are forbidden.

Such a marked graph cannot consist of the following pieces. Take two triangles, select an attachment vertex in each and connect those vertices by a path of arbitrary length. The two attachment vertices may even coincide. The two nonattachment vertices of each triangle have degree two. Arbitrary finite trees may be attached to the internal vertices of the path and to its ends. The conclusion does not bound the distance between the two triangles or the heights of attached trees.

The two nonattachment vertices of each triangle must carry different single marks. If both have $F$ they are one step apart. If both have $D$ the other path through the attachment vertex has length two. Thus from the attachment vertex both $F$ and $D$ are accessible by simple paths of lengths one and two. If the attachment vertices coincide, use a one-step $F$ path from one triangle and a two-step $F$ path from the other for a forbidden three-step path.

Now take distinct attachment vertices and number positions along the connecting path in order. Remove any trees attached to the ends. At each internal path vertex with branches retain just one branch, leaving the vertex of degree at least three. Prune branching inside each tree to at most two children in the same way. A degree-two path vertex with no branch must retain at least one mark. Each internal site now has one of the [nine local types in the unicyclic proof](eg64-dec10-two-mark-unicycle.en.md). Use only the actual depths guaranteed by the table, ignoring any other possible lengths.

Write $X$ for the left triangle, with both depth sets $\{1,2\}$. Add internal path vertices one at a time. At sites $i<j$ let the depths of marks of one kind be $a,b$. The actual path segment gives a simple path of length $a+j-i+b$ because the portions used at distinct sites are disjoint. Testing just $F$ exclusions $1,3,7$ and $D$ exclusions $2,6$ along the connecting segments yields the following table. The reduction to the nine branch types itself uses the full tree theorem.

| Current distance from left end | Can the right triangle follow here? | Surviving types if an internal site is added |
|---:|---:|---|
| 1 | No | Only $O$ with child tree of height one |
| 2 | No | Only $E$ with a leaf child |
| 3 | No | Only $S$, no branch and mark $F$ |
| 4 | No | None |

For example, an $F$ at depth zero or one at the first site makes a three-step path with the left triangle. An $F$ at depth four makes a seven-step path with the $F$ at depth two in that triangle. A first site marked just $D$ is two steps from a $D$ of depth one in the left triangle. Substitute the remaining entries into the same sum. No extension is possible at the fourth site, excluding connecting paths of arbitrary length.

This argument only treats triangles with no branches on their nonattachment vertices. Nor can a further cyclic piece attached to an internal vertex of the connecting path be replaced by one of the nine tree types without proof.
