# Decomposition when the longest terminal path is twice the shortest plus one

[中文原文](eg64-critical-two-terminal-networks.zh.md) · [Catalogue](../library.en.md#n054) · [Lean scope](../lean.en.md)

> Written and computational evidence. No complete Lean proof is claimed.

Let $G$ be a minimum-order Erdős–Gyárfás counterexample, $n=|V(G)|$. Let $H$ be a finite simple graph without power-of-two cycles, with at most $m$ vertices, distinct roots $s,t$ of degree at least two, all other vertices of degree at least three and $H+st$ 2-connected. Require $n>(2m+4)m$. Write $a,b$ for the shortest and longest simple $s,t$ path lengths in $H$. The [repeated series construction for small networks](eg64-spqr-series-order.zh.md) gives $b\ge2a+1$. Call networks attaining equality critical.

After Proposition 6.2 Garcia conjectures that the longest terminal path in a two-interface piece has at least twice the length of the shortest and reports a small-order enumeration. The extra step used here follows from the smaller-copy contradiction for a minimum-order counterexample cited above. The order comparison must be retained. See [Garcia, Proposition 6.2 and subsequent discussion](https://arxiv.org/html/2609.04686v1#S6).

**Conclusion.** If $a\le2$ then $b\ge2a+2$. Every critical network decomposes into 2-connected critical blocks separated by single bridges. If a 2-connected critical block becomes disconnected after deletion of the two roots, then $a$ must be a power of two. Removing the two edges to the original roots from one of the two branches leaves a smaller critical network of terminal distance exactly $a-1$. Thus if any critical network exists, one of minimum order is 2-connected, stays connected after both roots are removed and has terminal distance at least three.

The [twelve-step terminal path theorem with no order bound](eg64-long-terminal-paths-in-two-ended-networks.zh.md) further gives $2a+1=b\ge12$, so $a\ge6$ for every critical network. For a 2-connected critical block splitting on deletion of the roots, $a-1\ge6$ and $a$ is a power of two, so $a\ge8$. This strengthening uses the finite ear enumeration there. The series and parallel arguments below stand independently.

**Later results.** The [exclusion of critical parallel blocks](eg64-dec10-terminal.en.md) proves that every 2-connected critical block stays connected after deletion of both roots. A [further ear check](eg64-dec10-external.en.md) gives $b\ge16$, so a critical network must have $a\ge8$. We retain the earlier decomposition and estimates below.

## Series and parallel compositions

Both roots of any network satisfying the hypotheses have degree exactly two. If both have degree at least three the network itself is a smaller counterexample. If only one has degree two take two copies identified just there. This gives a smaller counterexample on at most $2m-1<n$ vertices. Every simple cycle in a one-vertex union lies in one copy.

Since $H+st$ is 2-connected, $H$ is connected and its blocks and cut vertices form a chain from $s$ to $t$. Otherwise a cut vertex would separate a branch without a root. The roots have degree at least two so neither end block is a bridge. Two consecutive bridges would share a nonroot cut vertex of degree two. Thus for $k$ nonbridge blocks the bridge count $h$ is at most $k-1$. Root each nonbridge block at its entry and exit. This gives a 2-connected network whose other vertices keep all their edges in $H$. The repeated series hypothesis applies and its extreme lengths satisfy $b_i\ge2a_i+1$. Choose paths independently in the blocks, giving
$$
                     b-2a=\sum_{i=1}^k(b_i-2a_i)-h\ge k-h\ge1.
$$

Overall equality requires and suffices that every block other than a bridge be critical and exactly one bridge separate each consecutive pair of nonbridge blocks. This includes $k=1$.

Suppose now $H$ itself is 2-connected and critical. If $a=1,b=3$, the three-step terminal path and the direct edge would form a four-cycle. Hence $a\ge2$. If $H-\{s,t\}$ is disconnected, every component must meet both roots by edges. Since the roots are nonadjacent and have degree two, there are exactly two components and each root sends one edge to each component. Within each component the two neighbors of the roots must be distinct. Otherwise their common neighbor would be the component's only exit, contradicting 2-connectivity for a nonsingleton component and having degree only two in $H$ for a singleton.

Take a component $D_i$ with its two outgoing edges and the original roots. Let $S_i$ be this branch's spectrum of simple $s,t$ paths. Identify the two degree-one ends and join two copies at that identified vertex. Since the neighbors inside the shore differ, the resulting graph is simple, with all degrees at least three and order below $n$. One copy must contain a power-of-two cycle. The component originally has none, so on restoration $S_i$ contains a power of two. The witnesses for the two branches cannot agree since equal paths would combine to a simple cycle of twice that power. The integer interval $[a,2a+1]$ can contain two different powers only when $a$ itself is a power of two, and those powers must be $a,2a$.

Root $D_i$ at the two neighbors within the shore. This core satisfies the small-network hypotheses. Its roots still have degree at least two after losing one edge each, the other vertices keep all their edges, and adding the terminal edge gives 2-connectivity. For the last assertion use 2-connectivity of $H$ directly. After deletion of any vertex replace a detour outside $D_i$ by the added edge. If a root is deleted, a simple path cannot detour into the other component and back through the sole remaining root. Thus writing $a_i=\min S_i,\ b_i=\max S_i$, removing and restoring the two steps at the original roots gives $b_i\ge2a_i-1$.

Call the branch containing $a$ the first and the one containing $2a$ the second. The second cannot contain $a$. Since $2a_2-1\le b_2\le2a+1$, we have $a_2=a+1,\ b_2=2a+1$. Its core has shortest length $a-1$ and longest $2a-1$, again critical. The first branch cannot contain $2a$ or $2a-1$ since these combine with $2a$ or $2a+1$ in the second to give a $4a$-cycle. Since $b_1\ge2a-1$, the first branch too must have $b_1=2a+1$. These restrictions hold simultaneously for the actual spectra of the two branches.

## Terminal distance two

Suppose a 2-connected critical $H$ has $a=2,\ b=5$. By absence of four-cycles the roots have a unique common neighbor $u$. Call their other neighbors $v,w$ respectively, with all three distinct. The parallel classification above already implies that $K=H-\{s,t\}$ is connected, since otherwise the shore containing $u$ would use it to meet both roots. In $K$ all vertices except $u,v,w$ have degree at least three, $v,w$ have degree at least two and $u$ at least one.

Every simple path between two interfaces in $u,v,w$ can be extended by two original edges to an $s,t$ path, so its length is at most three. Two more restrictions hold. Neither $u,v$ nor $u,w$ can have a two-step path since closing through $s$ or $t$ would give a four-cycle.

Add a vertex $q$ outside $K$ adjacent only to $u,v,w$. The resulting $J$ is 2-connected. Removing $q$ leaves connected $K$. After deleting any vertex of $K$, identify $s,t$ as $q$ in the connected vertex-deleted graph of $H$ and merge parallel edges. Connectivity persists.

If $K$ has a cycle $C$ of length $c\ge5$, consider an interface $r$ off $C$. In $J$ join $q,r$ to distinct vertices of $C$ by vertex-disjoint paths, stopping at first contact. The set version of Menger applies by 2-connectivity. Removing $q$ from the first path gives attachments of two distinct interfaces to the cycle, with at least one step from $r$. Together with the longer complementary arc they have length at least $1+\lceil c/2\rceil\ge4$, a contradiction. Thus all three interfaces lie on $C$. Each pair's longer complementary arc must also have at most three steps. This is impossible immediately for $c\ge7$. On a six-cycle the three points would have to be pairwise antipodal and on a five-cycle pairwise nonadjacent, both impossible.

Only triangles can therefore occur as simple cycles in $K$. Every block is a bridge or triangle. Indeed in a 2-connected block with a triangle and another vertex, the component of that vertex outside the triangle attaches at two or more triangle vertices. Its outside path with a two-edge triangle arc gives a cycle of at least four edges. Now $K$ has at least three vertices and cannot be a tree since only $u$ can be a leaf. With just one block it would be the triangle on $u,v,w$, containing the forbidden two-step path. With several blocks each bridge end block needs a degree-one vertex and each triangular end block two non-cut vertices of degree two. The only possible low-degree vertices are $u,v,w$ and only $u$ can be a leaf. Thus there must be just two end blocks, a bridge ending at $u$ and a triangle with $v,w$ as non-cut vertices. The block tree is a chain. An interior triangle would have another degree-two non-cut vertex, and consecutive bridges would have a degree-two cut vertex. Thus the only possibility is a triangle $pvw$ and bridge $pu$, again with a forbidden two-step path $u,p,v$.

This excludes both $a=1,2$ in 2-connected critical blocks. The series formula carries the conclusion to all rooted networks since every nonbridge block of a critical network now has terminal distance at least three.

## High-degree neighbors of roots and shortest paths

Take a 2-connected critical network. If a neighbor $u$ of $s$ has degree at least four, the other neighbor $v$ of $s$ has degree exactly three and some shortest $s,t$ path starts with $sv$. Here $a\ge3$ so the root neighborhoods are disjoint.

First record a completion fact. Suppose a connected graph on at most $m$ vertices without power-of-two cycles has only two possible low-degree vertices $p,q$, both of degree at least two, all others of degree at least three. Under the order bound above, both $p,q$ have degree exactly two and adding the terminal edge gives 2-connectivity. The degree claim follows by one-point gluing as before. If the completed graph has a cut vertex, after deleting it take a component containing neither surviving root. Such a component exists because any two surviving roots are adjacent and at least one root survives. Restore the cut vertex with its real edges to that component. The component vertices retain all their original edges and only the cut vertex may be deficient, with degree at least one. Three copies identified just at the cut vertex give a smaller counterexample on at most $3m<n$ vertices, a contradiction.

Delete $s$, leaving a connected graph with $u$ still of degree at least three and only $v,t$ possibly below three. The completion fact gives original degree three at $v$ and a qualified network rooted at $v,t$ in the remaining graph. Write $d,D$ for its minimum and maximum terminal lengths. Each path extends by $sv$, so
$$
                       a-1\le d,\qquad 2d+1\le D\le b-1=2a .
$$

Hence $d=a-1$, proving the shortest path assertion.

If the other root $t$ also has a neighbor of degree at least four, call its remaining neighbor $w$. When $H-\{s,t\}$ is connected, remove both roots simultaneously. Only $v,w$ may be below degree three and both still have degree at least two. The terminal distance $d'$ of this network satisfies
$$
                         a-2\le d',\qquad 2d'+1\le b-2=2a-1 .
$$

If $d'=a-1$ this gives a smaller critical network. If $d'=a-2$, one original shortest path simultaneously starts and ends with $sv,wt$. Thus for a minimum-order critical network we obtain a common constraint on a single shortest path.

## Terminal distance three in the subcubic case

If every nonroot vertex of $H$ is cubic then $b\ge8$. Indeed every vertex lies on a simple $s,t$ path since in the 2-connected graph $H+st$ it lies on a common cycle with the edge $st$, which can be removed. Thus all vertices are within distance $r=\lfloor b/2\rfloor$ of $\{s,t\}$. The roots have degree exactly two. Subcubicity bounds each radius-$r$ ball by $1+2+\cdots+2^r=2^{r+1}-1$ vertices. If $b\le7$ the graph has at most thirty vertices, contrary to the census of two-interface subcubic graphs up to order thirty. This step uses an existing computation. The earlier exclusion for $a=2$ in general degrees is purely combinatorial. See the [two-interface census and its range](inverse-distance.zh.md).

Hence a subcubic critical network has $a\ge4$. If it is 2-connected and deletion of the roots disconnects it, the core of the shore with the $2a$ path remains subcubic and critical with shortest length $a-1$. Thus $a-1\ge4$ and $a$ is a power of two, giving $a\ge8$.

## Stretch after restoring two leaf edges

If each actual network has a leaf edge added at each root of $H$, denote the restored shortest and longest terminal lengths by $A,B$. For $A=3,4$ the improvement above gives $B\ge2A$. For $A\ge5$ we already have $B\ge2A-1\ge9A/5$. Hence the $7/4$ in the [weighted $K_4$ criterion for actual networks](eg64-multiplicative-gaps-in-the-seven-k4-cycles.zh.md) can be raised uniformly to $9/5$. For each $R<4$ when the ratio of the minimum weights of the six chains is at most $R$, use $\rho<9/5$ there. Provided
$$
            3t(9/5-\rho)\ge(\rho+1)E
$$
and the piece-count and order requirements of the criterion hold, the original graph has a simple power-of-two cycle. Since $R=4$ is outside the equality range of the general multiplicative bound there, $\rho_*(4)<9/5$, giving a finite threshold also at weight ratio four. The decomposition alone does not exclude 2-connected critical networks with $a\ge3$ whose remainder after root deletion is connected. The later results narrow the remaining case to $a\ge8$.

If all stripped cores are subcubic, the preceding section also excludes equality at core terminal distance three. After restoring both ends, $A\le5$ gives $B\ge2A$ and $A\ge6$ gives $B\ge2A-1\ge11A/6$. In the displayed condition $9/5$ can then be replaced by $11/6$, with an explicit finite threshold for each fixed $R<5$.
