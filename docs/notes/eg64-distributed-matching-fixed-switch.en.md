# Rerouting by any fixed change in length in a distributed matching of two cycles

[中文原文](eg64-distributed-matching-fixed-switch.zh.md) · [Catalogue](../library.en.md#n112) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let two base cycles of length $n$ be joined by a perfect matching. Suppose that for any choice of $h$ consecutive vertices on the blue cycle and $h$ consecutive vertices on the red cycle, some matching edge joins these intervals. A simple cycle using exactly two matching edges consists of a blue arc, the two matching edges and a red arc. For arc lengths $a,b$ respectively, replacing the blue arc by the path through the red arc changes length by $e=2+b-a$.

**Theorem.** Suppose there are $p$ pairwise vertex-disjoint cycles of this form with blue arcs of length at most $w$ and the same nonzero integer change $e$. Set $d=|e|$ and take

$$s=d+2,\qquad q=d^2,\qquad k=q(s-1)+1,\qquad H=h\,s q^{3k},\qquad B=50(H+w+1).$$

If $p>4B(2+\max\{0,\lceil\log_2(n/B)\rceil\})$, then the graph contains a simple cycle of power-of-two length.

**Two adjacent intervals with sufficiently many reroutings.** Orient the blue cycle and mark the start of each selected blue arc. All marks are distinct. Let $L_0$ be the largest power of two at most $n/2$. Cover the blue cycle with at most four intervals of $L_0$ vertices. One contains at least $p/4$ marks. Repeatedly bisect it, keeping subintervals containing at least $B$ marks. If no split ever has both halves retained, the retained intervals form a chain. At each level the other half has fewer than $B$ marks, the last retained interval has fewer than $2B$ marks and every interval in the chain has length at least $B$. Hence the root interval has at most $B(2+\lceil\log_2(n/B)\rceil)$ marks, contrary to the hypothesis. Thus in unrolled coordinates along the blue cycle there are two adjacent intervals $[z,z+D-1]$ and $[z+D,z+2D-1]$ with at least $B$ marks each. Here $D$ is a power of two, $B\le D$ and $2D\le n/2$. This is the interval selection in the [three-anchor proof](eg64-pentagons-and-distributed-matching.zh.md).

**Choosing small intervals with common residues.** Let $\sigma$ be the sign of $e$. Take three large blue intervals starting at $z+i(D-4\sigma H)$ for $i=0,1,2$, each with $H$ vertices. Since $D\ge50H$ and $2D+9H<n$ the three are in order without repeated vertices. On the red cycle take any large interval of $H$ vertices, using consistent unrolled coordinates on each track. In each large blue interval choose $k$ disjoint small intervals of $h$ vertices. Divide the large red interval into $sq^{3k}$ small intervals of $h$ vertices. Here $sq^{3k}\ge k$ even for $d=1$.

For each pair of small intervals of opposite colors choose a matching edge and color it by the ordered pair of its blue and red end coordinates modulo $d$. There are at most $q^{3k}$ possible color sequences of a small red interval to the $3k$ small blue intervals. Thus we can keep $s$ small red intervals with identical color sequences. In each large blue interval keep $s$ small blue intervals whose edges to these red intervals all have the same color, since $k>q(s-1)$. Write $(b_i,r_i)$ for this common color in large blue interval $i$.

**Adjusting the residue of the closing path.** For even $d$ choose $i<j$ so that $b_i+r_i$ and $b_j+r_j$ have the same parity. For odd $d$ choose any $i<j$. Among the retained small intervals in large blue interval $i$ let $U_0,U_*$ be the leftmost and rightmost. Fix one small interval $V$ in large interval $j$. Fix one retained red interval $J_0$ and the chosen matching edges from $V$ to $J_0$ and from $J_0$ to $U_0$.

For each $1\le t\le d$ choose $t$ other distinct retained red intervals $J_1,\ldots,J_t$ and $t-1$ distinct retained blue intervals $U_1,\ldots,U_{t-1}$ between $U_0,U_*$. Let $U_t=U_*$. Visit in order

$$V,\ J_0,\ U_0,\ J_1,\ U_1,\ \ldots,\ J_t,\ U_*.$$

Between successive intervals follow the chosen matching edge. Within each intermediate interval join the entry and exit points along the interval. Then move forward on the blue cycle from the final matching end in $U_*$ to the first matching end in $V$. This cycle is simple since the intermediate intervals are disjoint and the intermediate blue ones all lie to the left of $U_*$, outside the long blue arc. Different matching edges in one small interval have distinct ends there since their opposite ends lie in different intervals.

Write $L_t$ for the length of this base cycle and $\ell$ for its fixed segment length inside $J_0$. All other intermediate small intervals contribute multiples of $d$ since entry and exit coordinates agree modulo $d$ within the interval. The directed length of the long blue arc is congruent to $b_j-b_i$, and there are $2(t+1)$ matching edges. Thus

$$L_t\equiv b_j-b_i+\ell+2(t+1)\pmod d.$$

For even $d$, $\ell\equiv r_j-r_i\pmod2$, so all the cycle lengths are even by the choice of $i,j$. Let $T=(j-i)D$, an even power of two. As $t$ runs from one to $d$, the right side runs through all residues for odd $d$ and all even residues for even $d$. Fix $t$ giving $L_t\equiv T\pmod d$.

**Rerouting inside the long blue arc.** The ends of the long blue arc lie in their respective large intervals, so its length differs from $(j-i)(D-4\sigma H)$ by less than $H$. The closing path uses at most $2t+1$ short segments within small intervals. Including its matching edges it has length at most $(2t+1)(h-1)+2(t+1)\le2H$. Therefore

$$H\le \sigma(T-L_t)\le11H.$$

In the original $D$-vertex half indexed by $i$, discard marks fewer than $10H$ steps from the left end or fewer than $10H+w+1$ steps from the right. The entire blue arc of every remaining mark lies strictly inside the long blue arc. Indeed the latter starts before $z+iD+5H$ and ends at or beyond $z+(i+1)D-8H$. Also discard every rerouting whose red arc meets the large red interval. This loses at most $H$ since the cycles are vertex-disjoint. At least $B-21H-w-1\ge11H$ reroutings remain. They can be performed independently since the red arcs avoid the closing path and the intermediate small blue intervals lie outside the long blue arc. Use exactly $|T-L_t|/d$ of them to obtain the desired simple $T$-cycle. ∎

**Corollary.** In a sequence of power-cycle-free graphs satisfying the interval condition with $h=o(n)$, for every fixed $m$ the largest packing of vertex-disjoint simple cycles of length at most $m$ using exactly two matching edges has size $o(n)$. Indeed on each cycle choose the shorter base arc as the segment to replace, giving positive $e=2+|a-b|$. Group by its base cycle and $e$, giving finitely many groups. In each group take $w=m$, so $B=O_m(h+1)=o(n)$ and $B(1+\log(n/B))=o(n)$. Each group therefore has size $o(n)$.

## A local form on the blue cycle

Fix $\delta,\eta>0$, an integer $w\ge1$ and a nonzero integer $e$. Suppose $n\to\infty$ and $h=o(n)$. On each blue cycle take intervals $U'\subset U$ with at least $\eta n$ steps between each end of $U'$ and the corresponding end of $U$. In $U'$ put at least $\delta n$ marks for the starts of forward blue arcs $P$ of length at most $w$. For each such arc give a simple replacement path $Q$ with the same ends, as follows.

* The sets $P\cup Q$ for distinct pairs are vertex-disjoint.
* We have $|E(Q)|-|E(P)|=e$, and every blue vertex of $Q$ lies on $P$ or outside $U$.

Then every sufficiently large graph has a simple cycle of power-of-two length. The replacement paths may use the matching repeatedly and their red vertices can lie in several intervals.

Take the largest power of two $L_0$ at most $\min(\eta n/4,n/4)$. From the left end of $U'$ cover it in the forward direction by successive intervals of $L_0$ vertices. The last may extend beyond the right end of $U'$ by at most $L_0$ vertices. At most $1+n/L_0=O_\eta(1)$ intervals suffice. One contains $\Omega_{\delta,\eta}(n)$ marks and still ends at least $\eta n-L_0$ steps before the right end of $U$. Apply the preceding bisection there. Since $B=o(n)$ and $B(2+\lceil\log_2(n/B)\rceil)=o(n)$, it gives the two adjacent halves with enough marks. All blue anchors and all blue vertices of the closing path are in $[z,z+2D+9H]$. Its left end lies in the root interval and its right end extends at most $9H+1=o(n)$ past that interval, so the full segment lies in $U$. All red vertices used in the closure lie in a single arbitrarily chosen $H$-vertex interval.

As above, for the chosen $i<j$ use marks passing both end-distance filters in the half $[z+iD,z+(i+1)D-1]$ with $i=0$ or $1$. At most $H$ replacement paths meet the large red interval. For each remaining pair $P,Q$, remove the interior of $P$ from the long blue arc and insert $Q$. The other blue vertices retained on the base cycle lie in $U$ outside the interior of $P$, so just the two ends of $P$ can meet $Q$. Distinct replacement paths are disjoint. Choose the number of reroutings using the base cycle length and congruence already obtained to make a simple power cycle.

The same proof can start directly from a specified root interval contained in $U$. Suppose it has $L$ vertices, with $L$ a power of two and $L\le n/2$, and at least $9H+1$ further vertices of $U$ follow its right end. More than $B(2+\max\{0,\lceil\log_2(L/B)\rceil\})$ marks meeting the disjointness and avoidance conditions in this interval suffice. In particular, with fixed $e,w$ and $L/h\to\infty$, a fixed positive density of marks in the root interval suffices.
