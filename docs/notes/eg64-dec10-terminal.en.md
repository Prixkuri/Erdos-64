# The two roots of a 2-connected critical network cannot form a cut pair

[中文原文](eg64-dec10-terminal.zh.md) · [Catalogue](../library.en.md#n097) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $n$ be the minimum order of a finite simple Erdős–Gyárfás counterexample. Let $H$ be a two-terminal network on at most $m$ vertices without a simple cycle of power-of-two length. Roots $s,t$ each have degree at least two and all other vertices degree at least three, and $H+st$ is 2-connected. Assume $n>(2m+4)m$. Write $S$ for the set of lengths of simple $s,t$ paths, $a=\min S$, $b=\max S$ and $\mathcal P=\{4,8,16,\ldots\}$. Only minimum order is used, with no extremal edge condition at this order.

## Excluding a critical parallel block

**Theorem.** If $H$ itself is 2-connected and $H-\{s,t\}$ is disconnected then $b\ge 2a+2$. Equivalently, each 2-connected block with $b=2a+1$ stays connected after removing its two network terminals.

**Proof.** The [earlier series and parallel classification](eg64-critical-two-terminal-networks.en.md) gives $b\ge 2a+1$. Assume equality. The classification also yields the following facts. We retain the length information on both sides.

1. Each of $s,t$ has degree exactly two and there are just two shores using one edge each at each root. Let $S_1,S_2$ be their $s,t$ path-length sets. Each shore has a terminal path of length in $\mathcal P$ and the two shores cannot have the same such length. In fact, identify the two leaf terminals on one shore and glue two copies at the merged vertex to apply minimality. Since $[a,2a+1]$ must contain two distinct powers, these can only be $a,2a$, with $a$ a power of two (in particular $a\ge4$).
2. Let the first shore contain $a$ and the second contain $2a$. Removing both leaf terminals on each shore gives a core still satisfying the network hypotheses. Thus, for $a_i=\min S_i,b_i=\max S_i$, restoring two steps to the stretch bound for the core gives $b_i\ge 2a_i-1$. The second shore cannot contain $a$, so $a_2\ge a+1$ and hence $b_2=2a+1$. The first shore cannot contain a terminal path of length $2a$ or $2a-1$ because it would form a $4a$-cycle with a path of length $2a$ or $2a+1$, respectively, in the second shore. Since $b_1\ge 2a-1$, this gives $b_1=2a+1$.

Now add $st$ to the **whole** graph $H$. The roots are nonadjacent since $a\ge4$. The resulting simple graph has minimum degree at least three and order less than $n$, hence has a power cycle. It must use the added edge and therefore leaves a terminal path of length $2^j-1$ in $S_1\cup S_2$. For a power of two $a\ge4$ the only such number in $[a,2a+1]$ is $2a-1$. Whichever shore contains the path, **the other also has a path of length $2a+1$**. The two meet only at the roots and form a $4a$-cycle, a contradiction. ∎

The series equality description of §6.86 still holds. This conclusion applies to every nonbridge block in it, including blocks that are not minimum-order critical blocks. It removes the entire parallel case that previously required a descent to terminal distance $a-1$. When the graph is 2-connected and stays connected after removal of the roots, the argument does not provide two internally disjoint paths of complementary lengths.

## Forcing lengths near powers with a prescribed root edge

The following requires neither 2-connectivity of $H$ nor $b=2a+1$. Suppose $a\ge4$. Prescribe an edge $su$ leaving either root, named $s$. There are two $s,t$ paths starting with $su$, one of length in $\mathcal P$ and another of length in $\mathcal P+1$. Without prescribing an edge, $S$ also meets each of $\mathcal P-1$ and $\mathcal P-2$.

**Proof.** Both roots have degree exactly two. With just one root of degree two, two copies glued at it already have minimum degree three. With neither, one copy suffices. Both graphs have no power cycle and order less than $n$. Let $v$ be the other neighbor of $s$. In $H-s$ only $u,v,t$ may have degree below three, and all three have degree at least two. The vertices $u,t$ are neither adjacent nor have a common neighbor in $H-s$, or $a\le3$.

First add $ut$ to $H-s$, then identify two copies only at $v$. This graph has minimum degree at least three and order less than $n$. Every cycle lies in a single copy, so a power cycle uses the new edge $ut$. Delete this edge and prepend $su$ at $u$ to obtain a terminal path of power length starting with the prescribed edge.

Instead identify $u,t$ in $H-s$, again gluing two copies at $v$. Since $u,t$ are nonadjacent with no common neighbor, identification creates neither loops nor parallel edges and lowers no other degree. A power cycle lies in one copy and at the merged vertex must use edges from both $u$ and $t$, or it would occur at the same length in $H-s$. Splitting the vertex yields a $u,t$ path of power length. Prepend $su$ for the second path.

Finally adding $st$ to the whole graph $H$ forces a $\mathcal P-1$ path. If we add a two-step path $szt$ instead, only $z$ is deficient. Gluing two copies at their vertices $z$ gives at most $2m+1$ vertices, still fewer than $n$. Each new cycle uses all of $szt$ and forces a $\mathcal P-2$ path. ∎

For example, in the critical case suppose a power of two $p$ satisfies $p/2+1<a$ and $2a+1<2p-2$. Then $p$ is the only possible power of two in $[a-1,2a+3]$. Thus $S$ contains the four consecutive numbers $p-2,p-1,p,p+1$. For each of $p,p+1$ one may prescribe the first root edge, or symmetrically the last. The proof does not allow simultaneous prescription of both ends.

## When $a\equiv1\pmod4$, missing length $a+1$ suffices to construct counterexamples

This construction does not assume a counterexample exists. Let a finite simple network $H$ have the above degree conditions, no power cycle and $b=2a+1$ but no terminal path of length $a+1$. If $w=a+1=2u$ with $u$ odd, then $H$ gives an explicit construction of Erdős–Gyárfás counterexamples of arbitrarily large order. The [earlier gaps at the two ends of a critical terminal spectrum](eg64-fringes-of-a-critical-two-terminal-network.zh.md) already gave a shortest-plus-one criterion for odd $w$. The extra operation here leaves a degree-two vertex at one junction and corrects its degree by gluing two copies.

For any sufficiently large $j$ with $2^j\equiv1\pmod u$, put $P=2^{j+1}$ and $r=(P-2)/w\ge3$. For $u=1$ the congruence is automatic. Arrange $r$ disjoint copies of $H$ in a ring, joining neighboring terminals by one edge except that one joining edge is replaced by a two-step path with new vertex $z$. Each simple cycle crossing copies uses every junction and one simple terminal path in each copy. Its minimum and maximum lengths are
$$
          r(a+1)+1=P-1,\qquad r(b+1)+1=2P-3 .
$$
The only power of two in this interval is $P$. Increasing the minimum by one requires exactly one copy to use a path of length $a+1$, so $P$ cannot occur. Each copy already has no power cycle. Only $z$ has degree below three. Glue two copies of the ring only at $z$ to obtain a counterexample of order exactly $2rh+1$ for $h=|V(H)|$. Increasing the admissible $j$ gives unbounded orders. ∎

This also gives a finite criterion for comparison with a minimum-order counterexample. If its order $n$ is known and a $P$ satisfying the congruence can be chosen with $2h(P-2)/w+1<n$, such a critical network must have a terminal path of length $a+1$. The quadratic order condition of §6.86 alone does not guarantee this extra inequality, particularly when the multiplicative order of two modulo odd $u$ is large. No concrete network with the required path-length gap is known here.

The proof with a prescribed first edge above uses the same one-vertex gluing method as the [edge addition and identification lemma for three-port small shores](eg64-three-port-small-shore-doubling.zh.md), applied here to the actual network remaining after removing a terminal.

For $a=9$ one can fix $w=10,P=32,r=3$. A critical network with shortest length nine and no path of length ten would require only six copies for a counterexample on $6h+1$ vertices. Hence under the original order condition of this note, a critical network of terminal distance nine must have a terminal path of length ten. This is strictly stronger than the earlier spectrum criterion allowing only identifications or single-edge joins. For instance, as an integer model alone, take $S=\{9\}\cup[11,19]_{\mathbb Z}$. The additive semigroups of differences from the two ends respectively have just the nonnegative gap $1$ and no nonnegative gaps. The earlier criterion would need $x=1$ and $y=-1,-2$, requiring $0$ or $1$ in the periodic residue classes of powers of two modulo ten, whereas the actual cycle is $2,4,8,6$. This integer model does not supply such a graph.
