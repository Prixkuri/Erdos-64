# First returns through a marked edge and bridges of a simple cycle

[中文原文](eg64-cubic-first-return-and-cycle-bridges.zh.md) · [Catalogue](../library.en.md#n056) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite connected simple cubic graph and $e=uv$ a nonbridge oriented $u\to v$. For a simple cycle $C$ through $e$ let $b(C)$ be its number of chords plus the number of components of $G-V(C)$, counting zero components for the empty complement. This is the usual count of $C$-bridges, with each chord a separate bridge.

**Theorem.** For every integer $R\ge1$ there exist $\eta>0$ and an integer $m_0$ with the following property. Suppose every induced ball of radius $R$ in $G$ contains a cycle. If the shortest simple cycle through $e$ has length at least $m_0$, then some simple cycle $C$ through $e$ satisfies
$$
                         b(C)>1+\eta |C| .
$$

In particular under these hypotheses, if the inequality fails for every simple cycle of non-power-of-two length through $e$, then a simple power-of-two cycle passes through $e$. This criterion allows arbitrary genus. The count leaves the length of the cycle with many bridges undetermined. When non-power-of-two cycles also have many bridges, their positions and internal path lengths still need to be exploited.

## Counting by the rank of the complement of a cycle

Put $r(J)=|E(J)|-|V(J)|+\operatorname{comp}(J)$. In the binary cycle space of $G$, exactly $2^{r(G)-1}$ even edge sets contain $e$, since $e$ belongs to some cycle. Each even edge set consists of vertex-disjoint simple cycles, so a specified edge in it belongs to a unique component cycle. If this cycle is $C$, the rest is an arbitrary even edge set in $G-V(C)$, giving $2^{r(G-V(C))}$ choices. See [random even edge sets and the cycle space construction](https://www.statslab.cam.ac.uk/~grg1000/papers/even11.pdf#page=3).

Let $t$ be the cycle length, $a$ its number of chords and $j$ the number of components of the complement. Deleting $V(C)$ removes $t$ vertices and $2t-a$ edges, so $r(G)-r(G-V(C))=t-a+1-j$. Substitution in the count gives
$$
              1=\sum_{C\ni e}2^{1-|C|}\,2^{b(C)-1}.               \tag{1}
$$

From the oriented edge $u\to v$ at each step choose uniformly between the two edges that avoid immediate reversal. For each $C\ni e$ the probability of following $C$ until the first repeated vertex and returning then to $u$ is $2^{1-|C|}$. These events for different cycles are disjoint. Thus (1) gives the exact weighting between the first-return law and the law of the component cycle in a uniform even edge set conditioned to contain $e$.

## A short extension with a repeated vertex from each directed edge

Put $B=4R+4$. From any current directed edge $u'\to v'$ some nonbacktracking extension of at most $B$ further steps repeats a vertex when considered together with the current edge. Delete $u'v'$ and run breadth-first search from $v'$. If $u'$ has distance at most $2R+1$, following a shortest path to $u'$ already repeats a vertex. Otherwise, if the whole component of $v'$ is within distance $R$, that component has minimum degree at least two and the ball contains a cycle. In the remaining case take a vertex $w$ at search depth $R+1$. Within $R$ steps from $w$ neither $v'$ nor $u'$ can be reached in the edge-deleted graph. Hence the original $R$-ball $B_R(w)$ lies in that graph within the radius-$(2R+1)$ ball at $v'$. By hypothesis it contains a cycle. In both cases with a cycle choose a nontree edge inside the ball. Follow the tree to one end, cross that edge, then follow the tree back until first repeating a vertex, in at most $2(2R+1)+1$ steps without immediate reversal.

Set $p=1-2^{-B}$. Starting with a given edge, each full block of $B$ steps has conditional probability at most $p$ of preserving distinct vertices. We use only one specific extension from the current directed edge as above. If it hits an earlier vertex from before the block even sooner, a repetition has already occurred. If $A_t$ is the probability that the first repetition is a return to the initial $u$ on edge number $t$, then
$$
        A_t\le p^{\lfloor(t-2)/B\rfloor}\quad(t\ge3).
$$

Choose $\eta=-\log_2(p)/(2B)>0$. We have $2^{\eta t}p^{\lfloor(t-2)/B\rfloor}\le p^{-1-2/B}(p^{1/(2B)})^t$, a summable bound. Take $m_0$ so the right-hand series from $m_0$ onward is less than one. If all the cycles have length at least $m_0$ and $b(C)\le1+\eta|C|$, then grouping by length bounds the right side of (1) by $\sum_{t\ge m_0}2^{\eta t}A_t<1$, a contradiction.

## Short external ears or cyclic shores with bounded cuts

Assume also that the whole graph is bridgeless. Put $K=\lceil4/\eta\rceil$ and fix an integer $M\ge K$. For the cycle $C$ given by the theorem at least one of the following holds.

- There are at least $\eta|C|/8$ vertex-disjoint short paths with both ends on $C$. Each is a chord or an external ear with interior avoiding $C$ of length at most $M+1$. All endpoints are distinct.
- There are at least $\eta|C|/8$ distinct components of $G-V(C)$ each with more than $M$ vertices, a cycle and at most $K$ edges to $C$.

If there are at least $\eta|C|/2$ chords, they already form a matching by cubicity. Otherwise there are more than $\eta|C|/2$ components off the cycle. They send at most $|C|$ edges in total to $C$, so at least $\eta|C|/4$ use at most $K$ each. If at least half of these have at most $M$ vertices, bridgelessness gives each at least two attachment edges. Join their ends inside the shore and add the attachment edges to get an external ear of length at most $M+1$. If the internal ends agree, use just the two edges. Different shores cannot share a cycle endpoint since each cycle vertex has at most one outside edge. Otherwise take the shores with more than $M$ vertices. A tree on $v$ vertices in a cubic graph has $v+2$ outgoing edges, so none of these shores is a tree.

For example, if every cyclic cut of at most $K$ edges has a shore of order at most $M$ and every cycle through $e$ is longer than $M$, the second outcome is impossible. The opposite side of each candidate large shore is connected and contains all of $C$. The length controlled here is the ear length in the host. Its ends can still be far apart along $C$.

## Tree balls near cycles with few bridges through an edge of an arbitrary cubic graph

**Theorem.** For each fixed $R\ge1$ there are $\eta_R,c_R>0$ and $m_R$. Let $e$ be a nonbridge of a finite connected simple cubic graph, with shortest cycle through $e$ of length at least $m_R$. Some simple cycle $C$ through $e$ has one of the following properties.

- $b(C)>1+\eta_R|C|$.
- At least $c_R|C|$ vertices at distance at most $R+1$ from $C$ are centers of pairwise vertex-disjoint radius-$R$ balls inducing trees in the whole graph.

Let $B=4R+4$, $p=1-2^{-B}$. For each directed edge, if a nonbacktracking extension of length $B$ gives a repeated vertex together with the current edge, fix one such extension. Label the two exits at each state to encode each extension as a word of $B$ bits. The breadth-first argument above also shows that if a state has no such word, from its head $v'$ in the graph with the current edge deleted one can reach a vertex $w$ at distance $R+1$ whose full $R$-ball is a tree. Indeed if that depth is empty, the tail is within distance $2R+1$ in the edge-deleted graph, or $B_R(w)$ contains a cycle, the earlier argument provides a sufficiently short extension with a repetition.

For a given target length $t$ consider the first $k=\lfloor(t-2)/B\rfloor$ full blocks before the first return. These blocks and the initial edge all precede the return. Introduce a second distribution. If a block's starting state has a fixed word causing a repetition, choose uniformly among the other $2^B-1$ words. Otherwise choose uniformly from all words. Sample the final remaining steps as usual. For a sample first returning at step $t$ none of the first $k$ blocks used its fixed word. Its original probability equals its probability in the new distribution times $p^j$, where $j$ counts the starts among the $k$ with a fixed word. Hence over length-$t$ cycles through the edge with $j\ge k/2$ the sum of $2^{1-t}$ is at most $p^{k/2}$.

Take $\eta_R=-\log_2(p)/(4B)$. Then $\sum_{t\ge m}2^{\eta_R t}p^{\lfloor(t-2)/B\rfloor/2}\to0$. Choose $m_R\ge4B+4$ so that this tail is below one. If the first alternative always fails, (1) forces a $t$-cycle with $j<k/2$. At least $t/(4B)$ distinct block starts on the cycle have no word causing a repetition, each corresponding to a tree-ball center as above. Keeping block starts at pairwise graph distance greater than $4R+2$ ensures the corresponding balls are disjoint. Each selected start eliminates at most $3\cdot2^{4R+2}-2$ candidates, so take $c_R=1/(4B(3\cdot2^{4R+2}-2))$.

Write $g_e$ for the shortest cycle length through $e$. If the whole graph has fewer than $c_Rg_e$ vertices whose induced radius-$R$ balls are trees, the second outcome is impossible. This allows some radius-$R$ balls with no cycles. In particular under the theorem's hypotheses, when all non-power-of-two simple cycles through the edge lack both structures there is an actual simple power-of-two cycle through $e$. It remains to exclude both structures at each edge in a general cubic counterexample. A given edge could also already lie on a bounded non-power-of-two cycle.

## Two distant prescribed vertices or edges simultaneously

**Theorem.** For each $R\ge1$ there are constants $a_R,c'_R>0$ and an integer $D_R$. In a finite connected simple cubic graph prescribe two vertices or two edges in the same 2-connected block. Suppose their distance in the whole graph is $D\ge D_R$, taking the minimum distance between ends for edges. A simple cycle $C$ containing both objects has length at least $2D$ and satisfies one of two conditions. Either $b(C)>1+a_R|C|$ or at least $c'_R|C|$ vertices within distance $R+1$ of $C$ are centers of pairwise vertex-disjoint radius-$R$ balls inducing trees. If every $R$-ball contains a cycle or the total number of tree-ball centers is below $2c'_R D$, the first alternative must hold.

**Fixing an actual path first.** For any directed simple path $P$ extendible to a simple cycle put $d=|P|\ge1$ and $k_P=\operatorname{comp}(G-E(P))$, deleting edges only and retaining all vertices. The even edge sets containing $E(P)$ form a nonempty affine family in which the differences run through the entire cycle space of $G-E(P)$. Thus the family has size $2^{r(G-E(P))}$. In each solution $P$ lies wholly on one component cycle since its internal vertices are saturated. Grouping by this cycle $C$ again gives $2^{r(G-V(C))}$ solutions for $C$. Since $r(G)-r(G-E(P))=d+1-k_P$, we obtain
$$
      1=\sum_{C\supset P}2^{-(|C|-d)}\,2^{b(C)-k_P}.            \tag{2}
$$

The first factor is the probability of continuing from the prescribed oriented $P$ and following precisely the complementary arc $Q$ in order. The events for different $C$ are disjoint since all require first repetition at closure to the start of $P$.

For prescribed vertices $x,y$ choose a shortest $x,y$ path $P$ among those extendible to a cycle. At least one exists by 2-connectivity of the block. For any $C\supset P$ the complementary arc $Q$ is itself an extendible $x,y$ path. Put $l=|Q|$, so $l\ge d\ge D$. For prescribed distant edges $e,f$, choose a shortest extendible path $P$ with first edge $e$ and last edge $f$. Two edges of one 2-connected block belong to a common cycle by subdividing each and applying Menger to the new vertices. Concatenate $e,Q,f$ in order with both specified edges reversed relative to $P$. The resulting path still extends to $C$. Thus $d\le l+2$ and $l\ge D$. In either case $2D\le |C|\le2l+2$.

**Sampling only the complementary arc.** Take $B,p$ as before and $a_R=-\log_2(p)/(8B)$. For fixed $l$ take $k=\lfloor(l-1)/B\rfloor$ full blocks after the last edge of $P$, all before closure. Use the comparison distribution excluding the fixed words that cause repetitions. For all closures of $l$ steps with $j\ge k/2$, the sum of $2^{-l}$ in (2) is at most $p^{k/2}$. If every $C$ satisfies $b(C)\le1+a_R|C|$, then $k_P\ge1$ bounds the entire contribution of these closures to (2) by
$$
       \sum_{l\ge D}2^{a_R(2l+2)}p^{\lfloor(l-1)/B\rfloor/2}.
$$

This tail tends to zero. Choose $D_R\ge4B+4$ making it less than one. Then some $C$ satisfies $j<k/2$. At least $l/(4B)$ distinct block starts on the complementary arc have the tree balls nearby, and $|C|\le2l+2\le3l$. Greedy selection by graph distance gives $c'_R=1/(12B(3\cdot2^{4R+2}-2))$.

In particular, in a sufficiently large 2-connected cubic graph one can first prescribe any edge $e$, then choose an edge $f$ at distance at least $D_R$ since fixed-radius balls have order bounded in terms of the radius. The resulting structure may pass through an edge already on a triangle or other short cycle. To apply the short external ear consequence use $\eta=a_R$ there. The witness through both specified objects may still have non-power-of-two length.

Minimality also controls the spans of some ears along the cycle. If an external ear $D'$ (including a chord) has both ends $x,y$ on $P$, then $|P[x,y]|\le|D'|$, since replacing $P[x,y]$ by $D'$ gives a path still closed to a simple cycle by the original $Q$. When prescribing first and last edges only apply this to replacements avoiding them, losing at most two ears in an endpoint-disjoint family. Among the remaining vertex-disjoint ears of length at most $L$ with both ends on this side, choose the first left endpoint in $P$ order, discard other ears starting in its interval, and repeat. Each step handles at most $L+1$ ears since the left endpoints differ. The selected base segments on $P$ are also vertex-disjoint, permitting independent substitutions that preserve simplicity and the prescribed objects. Each length increment is an integer from $0$ to $L-1$. The number of ears alone still need not ensure crossing a power of two.
