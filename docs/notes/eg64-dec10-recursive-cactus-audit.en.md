# Independent verification of the recursive cactus spectra

[中文原文](eg64-dec10-recursive-cactus-audit.zh.md) · [Catalogue](../library.en.md#n088) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

We check closure of seven cycle-root spectra and ten bridge-root spectra. Every number in a record separately represents the length of an actual simple path. Records only give lower bounds on the sets of lengths. Each concatenation takes just one number on either side.

## Interfaces and replacement

Bridges separate child branches entirely. Choose one actual path from the root of each of two different children to a mark. Concatenating them through the two bridges gives a simple path. In the one-child case we only add a mark at the new root. Branches or subgraphs carried by distinct sites on a cycle are also disjoint. Their two root paths can be joined by either simple arc between the sites. Thus the computation never requires two different depths in one branch to be realized by disjoint paths at the same time. To output a depth through the parent port, use just one cycle arc from that port to the chosen site and one path in the incoming branch there.

Suppose a branch containing a cycle meets the rest only at its root $z$. If its record contains both columns of the **complete** root spectrum of a permissible small replacement tree, put the tree root at the old $z$. At least one actual external edge remains. The small tree root already meets the degree and marking conditions with just one parent edge and also works with more external edges. A mark at the replacement root requires depth zero, ensuring that the old root already has this mark. Both branches meet the exterior only through $z$. A simple path with one external and one tree mark as ends can consequently be restored at the same $z$ using an old root path of equal length, still without repeated vertices. A simple path between marks of the small tree cannot leave and reenter the tree. Replacement reduces the number of cycles. We can therefore discard an entire branch when the conservative lower bound contains the tree spectrum. Agreement on some truncated depths with even one required tree depth missing does not suffice.

## Order bound for a cycle with a parent port

Write $M$ for an exceptional site obtained by shifting the seven cycle spectra and ten bridge spectra up one step and minimizing under inclusion. Let $X$ denote the unique parent port. Using the final alphabet, start at an $M$ and extend alternately to the right and left. At sixteen sites there is no legal centered window without $X$. A separate one-sided check appends only ordinary sites of the nine types after $M$. The numbers of remaining words after adding one through eight sites are
$$
10,\ 10,\ 6,\ 3,\ 3,\ 2,\ 2,\ 0.
$$
Thus every cycle with a parent port and an $M$ has at most 23 vertices. Indeed, suppose the length is at least 24. The sixteen-site window from seven places left to eight places right of each $M$ must contain $X$. For a fixed cyclic orientation all the $M$ sites and $X$ then lie in the sixteen-site arc from $X-8$ through $X+7$. Shorten the arc until both ends are special sites, at least one of them an $M$. Walking out of the arc from that end passes at least eight consecutive ordinary sites, contradicting the one-sided check. For a central cycle without a parent port containing an $M$, the sixteen-site window directly bounds the length by fifteen.

## Finite verification

The [independent program](../../computations/audit_dec10_recursive_cactus.py) does not import the spectrum generator. It takes the seven and ten rows as proposed inductive invariants. For each bridge combination it checks that there is an actual forbidden length, a complete small-tree spectrum or one of the ten rows contained in the output. This checks closure directly and is independent of the number of rows produced when iteration stabilizes.

For cycles the program uses the lengths of both arcs between different sites to rule out incompatible letters. At each step it chooses an unresolved site with the fewest feasible letters and propagates its constraints to all other sites. The original parity condition still applies to ordinary even-length segments eligible for removal. It does not apply to a segment containing $M$. If the segment contains $X$, the port must be at an even position where an $F$ may be supplied. For a cycle with a parent port take the union of the actual depths reached from every known site along the two arcs. The five small trees and seven target spectra have maximum depth eleven. The program ignores values above eleven only for this **containment test**. Testing forbidden lengths formed by joining two sites still uses all guaranteed depths in the letters.

Without a parent port, fixing one $M$ and testing all nonpower lengths from three to fifteen gave no legal cycle word. With a parent port fix $X$ and use reversal to place one chosen $M$ within half a turn from $X$. For every nonpower length from three to twenty-three there was no legal output lacking all the small replacement tree spectra and all seven target cycle spectra. The program also has three positive controls. Relaxing the exceptional-site requirement gives an ordinary triangle with a port and an ordinary 6-cycle without one. Dropping the last three recursive targets gives a triangle with an exceptional site missed by the first four rows. To reproduce the check run

~~~sh
python -B audit_dec10_recursive_cactus.py
~~~

The independent check covers the exceptional spectra recurrence and the exclusion of a central cycle with an exceptional site. The ordinary nine-type induction in the absence of exceptional sites, parity alignment and bipartite compression still use the [original proof](eg64-dec10-two-mark-cactus.en.md). This check has no Lean formalization.
