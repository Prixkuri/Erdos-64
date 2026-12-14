# §§6.9–6.13 · Odd cycles, separators and total length

[中文](separators.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§6.1–6.8](reductions.en.md) · [§§6.14–6.18 →](factors.en.md)

> Lean proves selected deletion, path and shore statements, and the total length theorem of §6.13. The odd-cycle dichotomy and some decomposition steps still require written arguments.

<a id="sec-6-9"></a>

## 6.9. Disjoint odd cycles or a unique common vertex

**Theorem 6.9.** Let $G$ have minimum order among all counterexamples. Either it has two vertex-disjoint odd cycles or there is a unique vertex $x$ on every odd cycle. In the latter case $|V(G)|$ is odd. In every two-coloring of $G-x$ the classes have equal sizes and each contains at least four neighbors of $x$ of degree exactly three in the original graph. Thus a global minimum counterexample of even order or maximum degree at most seven has two disjoint odd cycles.

**Proof.** Minimality makes $G$ connected and Theorem 6.8 gives an odd cycle. Suppose there are neither two disjoint odd cycles nor a vertex meeting all odd cycles. Give every edge a negative sign, making the negative cycles precisely the odd cycles. Slilaty calls an unbalanced signed graph with these two properties tangled. We examine the three alternatives in Theorem 1.2 for connected graphs. [Slilaty, Theorem 1.2](https://www.academia.edu/390665/Projective_Planar_Signed_Graphs_and_Tangled_Signed_Graphs) · [Journal version](https://doi.org/10.1016/j.jctb.2006.10.002)

1. **Projective plane embedding.** In this embedding the signature after vertex switching is determined by a closed dual curve. The sign of a walk closed in the graph records its intersection parity with the curve. Every boundary component of a regular neighborhood of the graph is a two-sided simple closed curve and separates the projective plane. It therefore crosses any closed curve evenly. Retracting the boundary to a facial walk preserves intersection parity, and switching preserves signs of closed walks. The original all-negative signature implies even boundary lengths. Minimum degree three prevents immediate reversal on a facial walk. A nonreversing closed walk of length four in a simple graph is a 4-cycle, so each boundary has length at least six. With $n,m,f$ vertices, edges and boundary components, $6f\le2m$. The projective plane has Euler characteristic one and each complementary surface has Euler characteristic at most its number of boundary components. Thus $1\le n-m+f$, forcing $m\le3(n-1)/2$ contrary to $2m\ge3n$.
2. **Underlying $K_5$ with possible loops or parallel edges.** Simplicity leaves only $K_5$, which has a 4-cycle.
3. **A balanced signed summand attached along $s$ vertices.** For $s=1,2,3$ the balanced side has order at least $2,3,5$ respectively. The sum identifies only a common $K_s$ and then removes its edges. Let $H$ consist of actual edges of the balanced side remaining in $G$. Each cycle remains positive and hence even in the all-negative signature. The $i$ vertices outside the overlap keep all incident edges and have degree at least three, with $i\ge1,1,2$ respectively. Remove isolated common vertices. Each remaining common vertex contributes at least $-1$ to $\sum(d_H-2)$, giving a total at least $i-s>-2$. A nonempty forest has total at most $-2$, so $H$ is cyclic. It is bipartite with at most three possible low-degree vertices, contrary to Theorem 6.8.

Thus some $x$ meets all odd cycles. Equal class sizes follow from strict expansion in §6.8, and $x$ has at least four neighbors in each class. Keep its edges to only one class. The resulting spanning bipartite graph has minimum degree at least two and contains a cycle. Its vertices of degree below three are precisely the originally cubic neighbors of $x$ in the other class. Theorem 6.8 requires at least four of them. Interchange the classes. The next four cycles prove uniqueness. ∎

**Four odd cycles meeting only at $x$.** In the second alternative let $P,Q$ be the originally cubic neighbors of $x$ in the two classes. There are four vertex-disjoint $P$–$Q$ paths in $G-x$. Joining both ends of each to $x$ gives four odd cycles. A vertex $y\ne x$ lies on at most one of them.

Otherwise the set version of Menger's theorem gives a set $S$ of at most three vertices, possibly including ends, separating $P\setminus S$ from $Q\setminus S$ in $G-x-S$. Take the components containing vertices of $P\setminus S$, together with $S$ and $x$. Keep the edges of $G-x$ among these vertices and reattach $x$ to all selected neighbors in the class of $P$, forming a bipartite graph $K$. All of $P$ is present, so $d_K(x)\ge4$. Each vertex in a chosen component keeps all its incident edges in $G-x$. An originally cubic neighbor of $x$ there belongs to $P$ and recovers its missing edge. A higher-degree neighbor retains degree at least three even after losing one. Only $S$ may have low degree. Remove isolated vertices. In $\sum(d_K-2)$, $x$ contributes at least two, $S$ at least $-3$ in total, and the others nonnegative amounts. This forces a cycle, contradicting Theorem 6.8.

**Two edge-disjoint perfect matchings after any vertex deletion.** First consider a general minimum counterexample. Let $I$ be a nonempty independent set, $R=N(I)$ with $|I|=t$, $|R|=t+1$. Choose three incident edges arbitrarily at each $i\in I$. Let $B$ be the bipartite graph of these actual edges on all vertices in $I\cup R$. For each $z\in R$ the number of spanning 2-factors of $B-z$ is odd. A spanning 2-factor consists of vertex-disjoint simple cycles covering every vertex.

Use the $3t$ edge variables and the polynomial of Theorem 6.8, with $z$ free on $R$, factors of degree at most two at its other vertices, and a linear factor on three variables at each vertex of $I$. A nonzero selection with product one gives a projection $J$ with only $z$ possibly of low degree. For $r$ active vertices, $3r-2\le2|E(J)|\le2t$. The repair of Theorem 6.8 would give a counterexample of order at most $2r-1<2t+1\le|V(G)|$. Thus only the origin gives product one.

The product has degree at most $2t+t=3t$ and sums to one on the Boolean cube. Summing variable by variable shows that only a monomial containing all variables can contribute. The degree bound requires precisely the full squarefree monomial and its coefficient is one. Each vertex of $R\setminus\{z\}$ must supply two incident variables and each vertex of $I$ one, without repetitions. The edges supplied by $R\setminus\{z\}$ give two at each of these vertices and each vertex of $I$, and none at $z$. These choices correspond exactly to spanning 2-factors of $B-z$, proving the parity assertion.

Return to the equal classes $U,W$ of $G-x$. Strict expansion in §6.8 implies $N(U)=W\cup\{x\}$. For $v\in W\cup\{x\}$ take $I=U,z=v$. For $v\in U$ interchange the classes. The 2-factor cycles are even, so alternating edges give two edge-disjoint perfect matchings. At every neighbor of $v$ on the intermediary side one can simultaneously prescribe any two other incident edges for the factor by choosing them and the edge to $v$ as the three candidates.

**Two odd cycles of power-of-two total length.** In the second alternative, for any original cubic vertex $v$ there exist two simple odd cycles $C_1,C_2$ avoiding $v$, meeting only at $x$, with

$$
|E(C_1)|+|E(C_2)|=2^k.
$$

One may instead prescribe an original edge for both cycles to avoid. Split $x$ into two nonadjacent vertices $x_U,x_W$ adjacent respectively to its original neighbors in $U,W$. The bipartite graph $F$ has $t+1$ vertices per side, with $|V(G)|=2t+1$ and $t\ge4$. Both copies of $x$ have degree at least four and all others retain their degrees. Delete $v$ or the corresponding edge of $F$ as appropriate. The resulting $F'$ has minimum degree at least two, at most three vertices below three and hence a cycle. Its order equals the original order after vertex deletion and exceeds it by one after edge deletion.

If $F'$ has no power cycle, apply the construction of Theorem 6.8 in a cyclic component to obtain a projection $J$. Let $k_0$ count its active vertices and $b$ the size of the side supplying midpoints of two-edge paths. Apart from the free vertex each active vertex has degree at least three, and each midpoint gives at most one edge. Thus

$$
3k_0-2\le 2|E(J)|\le 2b\le2(t+1).
$$

Peeling a possible leaf and gluing two copies if needed gives a counterexample of order at most $2k_0-1\le(4t+5)/3<2t+1$, contrary to global minimality. Thus $F'$ has a simple power cycle. It must use both copies of $x$, or merging gives an original simple cycle of that length. The copies have opposite colors and are nonadjacent, so cutting at them gives internally disjoint odd paths of at least three steps each, with distinct internal vertices. Merging yields the odd cycles claimed.

**Prescribing one edge on each cycle.** Take two distinct neighbors $p_1,p_2$ of $x$ in the same class. One can choose cycles with the total length above such that $xp_1\in E(C_1)$, $xp_2\in E(C_2)$, with sum at most $2\lfloor(2t+4)/3\rfloor$. The neighbors may have any degrees.

In $F$ put the copy of $x$ joined to $p_1,p_2$ on the midpoint side $B$ and give it just these two candidates. Choose three at each other vertex of $B$. The opposite side is $A$, again of size $t+1$. Use Theorem 6.8 on the actual candidate variables, with degree at most two at ordinary vertices of $A$ and one free vertex. Some $A$ vertices may have few candidates, but at product one every active ordinary vertex has degree at least three, as required for projection. All $B$ factors are linear, the special one being $1+x_1+x_2$. There are $3t+2$ variables and total degree at most $2t+(t+1)=3t+1$, giving a nontrivial projection $J$.

There is no 4-cycle in $F$. A cycle through both copies of $x$ has length at least six, and any other 4-cycle would project back to the original graph. Thus $J$ is simple. Counting active vertices gives $|V(J)|\le\lfloor(2t+4)/3\rfloor$. Without a power cycle its repair would yield a smaller counterexample. Doubling the edges of a power cycle in $J$ gives one in $F$ within the length bound. It uses both copies of $x$ and both edges at the copy with just two candidates. On merging, each of the two parts uses one of the prescribed edges.

**From a total length to one simple cycle.** Put $P=|E(C_1)|+|E(C_2)|=2^k\ge8$. For $u\in C_1-x$, $v\in C_2-x$ a length-$\ell$ path between them internally avoiding both cycles can be closed with a $u,x$ arc and an $x,v$ arc. Each odd cycle offers an odd arc and an even arc. Of the four combinations, the two producing even cycles are complementary. Call their arc sums $d,P-d$ with $d\le P/2$. The colors of $u,v$ determine the parity of all such external paths through $G-x$, so $d$ is fixed by the ends and the cycles. The resulting simple even cycles have lengths $\ell+d$ and $\ell+P-d$. An external path of length $d$ gives a $P$-cycle. If $d<P/2$, length $P/2-d$ also works, giving a $P/2$-cycle.

Neither path length has been forced for the prescribed ends. In the other branch, with two disjoint odd cycles, one likewise needs control of the length obtained by joining them.

<a id="sec-6-10"></a>

## 6.10. Two near-power path lengths for the same pair of ends

**Theorem 6.10.** Let $G$ be a global minimum-order counterexample. Take a nonempty independent set $I$ with $R=N_G(I)$, $|I|=t$ and $|R|=t+1$. Retain only the edges between $I$ and $R$ to form the bipartite graph $B$. For distinct $u,v\in R$ there are simple $u,v$ paths in $B$ of the two lengths

$$
2^j\quad\text{and}\quad 2^k-2,\qquad j,k\ge2.
$$

The exponents are chosen separately. The second path can have just two steps, but has at least six if $u,v$ have no common neighbor in $I$. The proof gives $2^j\le2\lfloor(2t+2)/3\rfloor$ and $2^k\le2\lfloor(2t+4)/3\rfloor$.

**Common count.** In the two auxiliary simple bipartite graphs below write $A$ for the projection side and $D$ for the midpoint side. Both have size $s$. Choose three candidate edges at each vertex of $D$, allowing at most one vertex just two candidates. Impose no minimum degree on $A$. If there is a 4-cycle in the candidate graph take it. Otherwise apply the Boolean polynomial of Theorem 6.8 with one free vertex in $A$ and linear factors on $D$. There are at least $3s-1$ variables and degree at most $2(s-1)+s=3s-2$, giving a nonzero selection. For the $r$ active vertices of the simple projection $J$ we have $3r-2\le2|E(J)|\le2s$. If $J$ has no power cycle, repair its at most one low-degree vertex to obtain a counterexample of order at most $2r-1$. Both constructions have $s\le t+1$. Since $t\ge2$ by the minimum degree condition,

$$
2r-1\le (4t+5)/3<2t+1\le |V(G)|.
$$

This contradicts minimality. Doubling the edges of the power cycle of $J$ gives a simple power cycle of length at most $2\lfloor(2s+2)/3\rfloor$ in the candidate graph. The direct 4-cycle case has the same bound.

1. **Identifying ends to get $2^j$ steps.** Identify $u,v$ in $B$ and merge parallel edges. Take the resulting side of $R$ as $A$ and $D=I$, so $s=t$. Since $G$ has no 4-cycle, at most one vertex of $I$ is adjacent to both $u,v$ and only that vertex can drop to degree two. The power cycle above must use the identified vertex. If the two incident cycle edges came from the same end, this would already be an original cycle in $B$, a contradiction. Thus splitting gives a simple $u,v$ path of the same length. Even after merging parallel edges one can take any preimage for each cycle edge. A same-end choice would give the contradiction just described.
2. **Adding a two-step path to get $2^k-2$ steps.** Add a new vertex $y$ adjacent only to $u,v$. Now $A=R$, $D=I\cup\{y\}$, $s=t+1$, and $y$ alone needs two candidates. The resulting power cycle must use $y$ since otherwise it lies in $B$. Removing the edges of $u,y,v$ gives the required simple path. ∎

**Closing in the original graph.** If $uv$ is an edge within $R$, it lies on simple odd cycles of both lengths $2^j+1$ and $2^k-1$. A common neighbor $w$ outside $I\cup R$ would close the second path via $u,w,v$ to a power cycle. Thus every vertex outside $I\cup R$ has at most one neighbor in $R$.

In the common-vertex case of Theorem 6.9 take the two-coloring $U,W$ of $G-x$. We have $|U|=|W|$ and $N_G(U)=W\cup\{x\}$ and the converse. For each ordinary vertex $p$ choose the neighborhood side containing $p,x$. The theorem supplies both near-power paths from $p$ to $x$. If $xp\in E(G)$ it is outside this bipartite subgraph and closes both paths by the same prescribed edge. The odd lengths have residues one and three modulo four, and the latter witness can be a triangle if $xp$ lies on one.

**A restriction at a fixed end.** If $xp$ lies on no triangle, the odd cycle of length of the form $2^j+1$ can return to $x$ via at least two different originally cubic neighbors. Identification of $p,x$ in the first construction creates no parallel edges. Each vertex of $I$ still has degree at least three. Exclude the edge to the identified vertex at every originally higher-degree neighbor of $x$, leaving three choices there. Also exclude this edge at any prescribed originally cubic $q_0\in I\cap N_G(x)$, taking the other two choices there. The common count applies and returns to $x$ through a cubic neighbor different from $q_0$. Even prescribing $xp$ does not by itself join the two kinds of lengths in $G-x$ into a simple cycle of power length.

**Simultaneous avoidance.** For any nonempty set $A$ write $q_A(w)=\mathbf1_{\{|N(w)\cap A|\ge2\}}+\mathbf1_{\{|N(w)\cap A|\ge3\}}$. A global minimum counterexample satisfies

$$
\sum_{w\notin A}q_A(w)\le 2|A|-2.
$$

Otherwise take the midpoints with $q_A(w)>0$, choose two or three edges at each and leave one vertex of $A$ free. The variable count minus the sum of degrees of midpoint factors is precisely $\sum q_A(w)>2(|A|-1)$. A nonzero projection exists. It is simple because the original graph has no 4-cycle, and avoids power cycles because each cycle would lift with twice its length. The repair gives a counterexample of order at most $2|A|-1$. But each midpoint contributes at most two, so at least $|A|$ midpoints occur and the original order is at least $2|A|$, a contradiction.

In Theorem 6.10 take $T\subseteq R\setminus\{u,v\}$ and let $L(T)=\sum_{i\in I}(2-q_{R\setminus T}(i))$. For $A=R\setminus T$ the inequality gives $L(T)\ge2|T|+\sum_{w\in T}q_A(w)$. If $L(T)=2|T|$, both paths can be found in $B-T$. The contribution of $I$ is then $2t-2|T|$. Identifying $u,v$ loses at most one unit at one midpoint and leaves $t-|T|$ projection vertices. Adding a two-step path gains one unit and leaves $t+1-|T|$ projection vertices. Each contribution exceeds twice the number of projection vertices minus two. The count needs at most $t+1$ midpoints for the reduction and the direct 4-cycle case still gives the desired path.

For example, suppose the common vertex $x$ alone has degree above three. For $p\in W\cap N(x)$ both paths can avoid every other neighbor of $x$ in $W$. Take $I=U$, $R=W\cup\{x\}$ and $T=(W\cap N(x))\setminus\{p\}$. Each $i\in I$ has three original crossing edges and at most one neighbor in $T$, or it would share two neighbors with $x$. Each $w\in T$ has exactly two neighbors in $I$, giving $L(T)=2|T|$. Thus both near-power odd cycles through $xp$ avoid all of $T$.

**Near-power even cycles on the same edge.** In the branch where $x$ meets all odd cycles let $U,W$ be the classes of $G-x$. Let $a$ count the originally cubic neighbors of $x$ in $U$, and put $s=|W\cap N(x)|$. Interchange classes to have $s\ge a$. At least $s-a+3$ edges from $x$ to $W$ each lie on two distinct simple even cycles, one of length a power of two plus two and one a power of two minus two. For each selected $xw$ the cycles continue by different edges both at $x$ and at $w$. Even if both have length six they are distinct. Including the two odd cycles above gives four witnesses per selected edge. Identify some same-class neighbors and add private two-step paths at others. Mixed ends would give an original power cycle of the same length. To control the direction at the other endpoint of the common edge one may delete a prescribed first edge before reduction. When $a=4,s\ge5$ or $a=5,s\ge6$ this side also gives two simple even cycles meeting only at $x$ with power-of-two total length. [Proof, residues and grouped closure](../notes/near-dyadic-even-returns.zh.md)

**Different partners among same-class neighbors.** For each class with $s\ge a$, at least $s-a+4$ neighbors $w$ each admit two different partners. Each partnership occurs in a collection of simple even cycles meeting only at $x$ with power-of-two total length. One cycle uses $xw$ and the edge to its partner at $x$. For $s=a=4$ at least two of the three pairings of the four neighbors are realized by two disjoint actual paths. For each realization closing the paths through $x$ gives two cycles with power-of-two total length. [Single midpoint and arbitrary pairings](../notes/near-dyadic-even-returns.zh.md)

<a id="sec-6-11"></a>

## 6.11. Odd lengths on the two sides of a small cut

**Lemma.** Let a global minimum counterexample have order $n$ and let $D$ be a connected subgraph of order $m$ with $2m-3<n$ and $m<n$. If $\delta(D)\ge2$ and at most two vertices have degree two, $D$ has a simple odd cycle of length $P+1$ or $P+3$ for a power of two $4\le P\le m-1$.

First, any nonempty simple graph $J$ produced below with at most one bivalent vertex, all others of degree at least three, and $|V(J)|\le m-1$ must have a power cycle. Without a bivalent vertex this follows from minimality. With one, glue two copies at that vertex. The order is at most $2m-3<n$ and each simple cycle stays in one copy.

Choose a bivalent vertex $a$ of $D$, which must exist by minimality. Let $h,k$ be its neighbors.

- If $hk$ is absent, remove $a$ and add $hk$. At most one bivalent vertex remains. The new $P$-cycle uses the new edge, and substituting $h,a,k$ gives length $P+1$.
- If $ahk$ is a triangle it cannot contain another bivalent vertex. Otherwise remove the two bivalent vertices. Only the third corner loses degree. If it becomes a leaf, remove it too, possibly leaving a bivalent vertex only at its outside neighbor. The remainder is nonempty since this corner originally had degree at least three with an outside neighbor. The previous paragraph would force a power cycle in a proper subgraph of $D$. Thus $h,k$ have degree at least three. If either has degree at least four, remove $a$, identify $h,k$ and omit the loop. They have no common neighbor other than $a$ by the 4-cycle exclusion. The identified vertex has degree $d_D(h)+d_D(k)-4\ge3$. Opening the resulting $P$-cycle must use different original corners, so closing with $hk$ gives length $P+1$.
- Finally suppose $h,k$ in the triangle are both cubic. Their outside neighbors $u,w$ are distinct and nonadjacent by absence of 4-cycles. Delete $a,h,k$ and add $uw$. The new $P$-cycle must use $uw$. Substituting $u,h,a,k,w$ gives length $P+3$, while $u,h,k,w$ also gives length $P+2$.

In all cases the $P$-cycle occurs on at most $m-1$ vertices, as claimed. ∎

For instance, at a cut vertex $v$ of a global minimum counterexample, two different components of $G-v$ contain such near-power odd cycles. Take a smallest component $D$ of size $m\le(n-1)/2$. The vertex $v$ has at most two neighbors in it since otherwise $D+v$ would be a smaller counterexample. With one neighbor, $D$ has at most one degree deficit and gluing copies gives a strict reduction. With two neighbors, gluing two copies of $D+v$ at $v$ gives a counterexample of order $2m+1$. Thus $2m+1=n$ and there are precisely two equal components. The same argument applies to the other component. Both sides qualify for the lemma after deletion of $v$. In the 2-edge-cut decomposition below the lemma applies to every piece of at most half the total order. At most one piece is exceptional and the odd cycles obtained are vertex-disjoint.

<a id="sec-6-12"></a>

## 6.12. Largest piece in a cyclic decomposition by 2-edge cuts

**Theorem 6.12.** Suppose a 2-connected global minimum counterexample $G$ is partitioned into $r\ge2$ vertex-disjoint connected subgraphs $H_i$ arranged in a ring. Piece $i$ has distinct ends $s_i,t_i$ and the interpiece edges are precisely $t_i s_{i+1}$ with cyclic indices. If every piece has order at most $M$, then

$$
n=|V(G)|\le 2^{\lfloor M/2\rfloor+8}M^5.
$$

Hence the largest piece has order $\Omega(\log n)$. The pieces may differ and original endpoint degrees may exceed three. Global minimality is used twice, first to compare copies of a single piece and then to reconnect a subset of the original pieces.

Any 2-edge cut in a 2-connected minimum counterexample gives such a decomposition. Delete one edge $e$ of the cut temporarily. The graph $G-e$ is connected and all its bridges separate the ends of $e$, since otherwise a bridge would remain upon restoration. Remove all bridges and contract each remaining component to one vertex. The resulting tree is exactly the path between the two ends. Restoring $e$ gives the ring. A singleton piece would have original degree two. In a nonsingleton piece coincident attachments would give a cut vertex of $G$. Thus the endpoint conditions hold.

**Lengths per piece.** Let $D_i$ consist of all lengths of simple $s_i,t_i$ paths in $H_i$, increased by one for the outgoing edge. With $a_i=\min D_i$ and $b_i=\max D_i$ we have $2\le a_i\le b_i\le M$. The crossing lengths are exactly $D_1+\cdots+D_r$. A simple cycle leaving a piece uses both external edges and hence traverses every piece in order. Conversely choose a path independently in each piece and close the ring.

Each $D_i$ contains a pair differing by one or two. In fact $H_i+s_it_i$ is 2-connected. After a vertex deletion any excursion outside this piece in the original graph can be replaced by the added edge. If one end was deleted the outside cannot join distinct remaining components of the piece. All nonterminal degrees are at least three, so use the rooted path theorem of Gao, Huo, Liu and Ma with $k=2$. Each $D_i$ also has both parities. The minimum degree of $H_i$ is at least two and only its ends may fall below three. Theorem 6.8 gives an odd cycle in it. In $H_i+s_it_i$ use Menger's theorem to join the two terminals to the odd cycle by disjoint paths, stopping at their first cycle vertices and allowing trivial paths. They cannot use the added edge since each terminal already belongs to one path. Following complementary arcs of the odd cycle gives terminal paths of opposite parities. [Rooted path theorem 3.1](https://arxiv.org/pdf/1904.08126#page=5)

**An interval in the sumset.** Suppose $n>2^{\lfloor M/2\rfloor+8}M^5$. In particular $M\ge3$ and $r\ge n/M>2M+1$. If some $b_i<2a_i$, take the least power of two $P\ge4a_i b_i$ and put $h=\lfloor P/a_i\rfloor+1$. Then

$$
P<h a_i\le h b_i\le P b_i/a_i+b_i<2P.
$$

Join $h$ copies of this piece in a ring in the same manner. Every crossing cycle has length strictly between $P$ and $2P$ and internal cycles avoid powers. This is a simple graph of minimum degree at least three and $3\le h\le9M$, so its order is at most $9M^2<n$, a contradiction. Thus $b_i\ge2a_i$ for every piece.

Put $L=\sum_i a_i$, $U=\sum_i b_i$, $C=M(M+1)$. If $M$ pieces supply unit differences, independent choices give an integer interval of width $M$. Otherwise $M$ pieces supply two-step differences. Use one additional piece with an odd difference $d_0\le M-1$. After translation we have $0,2,\ldots,2M$ and their translates by $d_0$. Their union contains an integer interval of width at least $M$. At most $M+1$ pieces were used, so the losses at either end relative to their all-shortest and all-longest choices are at most $C$. Add remaining pieces one by one, translating the interval by $a_i$ and $b_i$. The intervals overlap or touch since $b_i-a_i<M$. Thus

$$
[L+C,U-C]\cap\mathbb Z\ \subseteq\ D_1+\cdots+D_r.
$$

This interval misses powers of two, so $0\le E=U-2L<3C$. Otherwise its upper endpoint would be at least twice its lower endpoint. Fewer than $3C$ pieces have $b_i>2a_i$. Take $2P$ to be the least power of two at least $L+C$. Then $2P>U-C$ and $P<L+C$, so $g=P-L$ satisfies $|g|<C$.

**Restoring the scale from a shorter ring.** Retain every piece with $b_i>2a_i$. Group equality pieces $b_i=2a_i$ by $a_i$ and select the group of greatest total weight. Denote its weight per piece by $d$ and its size by $h_d$. There are at most $M$ equality groups and $L\ge2n/M$, so

$$
d h_d\ge (L-3CM)/M\ge 2n/M^2-3C.
$$

From each other weight group of size $h$ keep only $h\bmod d$ pieces. The retained minimum length $L_0$, excluding the group of weight $d$, satisfies $L_0\equiv L\pmod d$ and $L_0\le3CM+M^3\le5M^3$.

Choose a power of two $P'$ satisfying

$$
16M^3\le P'\le 2^{\lfloor M/2\rfloor+5}M^3,\qquad P'\equiv P\pmod d.
$$

Write $d$ as a power of two times an odd number $d_o$. Among the first $d$ exponents starting at $\lceil\log_2(16M^3)\rceil$ choose one congruent to the exponent of $P$ modulo $\operatorname{ord}_{d_o}(2)$, using period one for $d_o=1$. The period is at most $d$, and $2d\le M$ since $b_i=2d$ in the selected group. Both powers are divisible by the power-of-two part of $d$. The assumed lower bound on $n$ ensures $P'<P$ and $dh_d\ge P'+C$.

Set $L'=P'-g$ and keep $(L'-L_0)/d$ pieces from the group of weight $d$. This is an integer at most $h_d$, and $L'-L_0>3M$ ensures more than two retained pieces. Reconnect the retained pieces in a ring. Since $L'<L$ the new graph has strictly smaller order. It remains simple of minimum degree at least three, so has a power cycle. This must cross every retained piece as no internal cycle qualifies. All deleted pieces have $b_i=2a_i$, so the new crossing lengths belong to $[L',2L'+E]$. Since $|P'-L'|<C$, $E<3C$ and $P'\ge16M^3$, the only possible powers there are $P',2P'$.

For length $P'$ restore the original ring order using shortest paths on all deleted pieces. This adds $L-L'=P-P'$, giving length $P$ in the original graph. For $2P'$ use longest paths, adding $2(L-L')$ and giving length $2P$. Both contradict the original hypothesis. ∎

The first part gives a smaller bound in a special case. Already $n>9M^2$ implies $b_i\ge2a_i$ with fewer than $3M(M+1)$ strict inequalities. Thus if no piece has longest terminal path exactly twice its shortest terminal path plus one, $n\le3M^2(M+1)$. The pieces may differ. A 2-edge cut with a large shore may satisfy these inequalities, and 3-edge-connected graphs need not give such a decomposition.

<a id="sec-6-13"></a>

## 6.13. Prescribing the total length of disjoint simple cycles

**Edge-disjoint cycles at every order.** Let $G$ be connected of minimum degree at least three, let $r=|E|-|V|+1$, and choose a power of two $P<r\le2P$. For every edge $e$, $G-e$ has a family of edge-disjoint simple cycles of total length exactly $P$ or $2P$. In a cubic graph these are also vertex-disjoint. A polynomial of degree at most $P-1$ on the cycle space detects the low binary digits of the edge count. First delete a set of edges so that every even edge set has size strictly below $3P$. An independent small-order check covered all labeled graphs on four to six vertices satisfying the degree condition, 1,885 graphs and 20,641 choices of a prescribed edge, with a witness in each case. [All-order proof and short-cycle totals](../notes/dyadic-cycle-packings.en.md)

**Vertex-disjoint cycles with no upper degree bound.** For sufficiently large $n$, every $n$-vertex finite simple graph of minimum degree at least three contains $O(\log n)$ vertex-disjoint simple cycles whose total length is a power of two of size $O((\log n)^2)$. In a counterexample, for some absolute $C,c>0$ every power of two in $[C\log n,cn]$ is realized. One may fix a single family of short disjoint cycles and take a subfamily for each target. Joining a disconnected witness into one simple cycle while preserving its total length remains unresolved here. [Vertex-disjoint proof, degree-two counts and interval](../notes/vertex-disjoint-dyadic-total.zh.md) · [Liu–Montgomery on high average degree](https://arxiv.org/pdf/2010.15802#page=3)
