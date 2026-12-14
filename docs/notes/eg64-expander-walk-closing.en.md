# Closing three loop-erased random walks into a cycle of prescribed even length

[中文原文](eg64-expander-walk-closing.zh.md) · [Catalogue](../library.en.md#n129) · [Lean scope](../lean.en.md)

> Partial Lean coverage. Only the identified statements are formalized.

Lean covers the [collision bound for the stopping-time scheme](../../lean/Erdos64/ExpanderClosingUnion.lean#L127) and [closure from packed data](../../lean/Erdos64/ExpanderEvenWindow.lean#L8), budgeting $18(L+1)$ sites of each type in the latter. The separate version sampling all bridges in advance in the first part is a written argument.

Let $G$ be a finite simple graph on $n$ vertices with maximum degree at most a fixed $D$. Use a symmetric lazy random walk with transition probability $1/(2D)$ along each original edge and holding probability $1-d(v)/(2D)$ at $v$. Its stationary distribution is uniform. Suppose an integer $L=O(\log n)$ satisfies

$$
  |nK^t(x,y)-1|\le\tfrac13\qquad(t\ge L,\ x,y\in V(G)),
$$

where $K$ is the transition matrix. With fixed positive expansion and bounded maximum degree the lazy chain spectral gap gives such an $L$. Below we use only this mixing inequality.

Take even integers $P$ varying with $n$ and satisfying

$$
  \frac{P}{\log n}\longrightarrow\infty,\qquad
  \frac{P^3\log^5 n}{n}\longrightarrow0 .
$$

In particular the second condition allows $P$ as large as the greatest even integer below $n^{1/3}/\log^2 n$. Set

$$
T=\lfloor P/10\rfloor,\qquad N=(5P+1)(L+1),\qquad m=P/2-5L.
$$

Take three independent $N$-step walks $X^1,X^2,X^3$ from the uniform stationary distribution. Loop erasure is always chronological and removes holding steps too. The following holds for sufficiently large $n$.

**Closure lemma.** Suppose the following adjustment conditions hold simultaneously, an event $\mathcal A$. Each walk has adjustment sites in time interval $[2L+1,T]$. Each site consists of two simple paths with the same ends. The shorter one is exactly the segment actually traversed in some interval $[u,v]\subseteq[2L+1,T]$. The final loop-erased path retains the short paths intact and in order. The alternative longer path may share internal vertices with its own short path, but none of its internal vertices belongs to $\{X^i_j:0\le j<u\text{ or }v<j\le N\}$. Sites of the same walk occupy disjoint vertex sets. Every vertex of a site lies in some $B_M(X^i_j)$ with $2L<j\le T$ and fixed $M$. The two path lengths differ by an element of $\{1,\ldots,B\}$ with $B$ fixed. For each walk $i$ there is a nonempty set $S_i$ of differences with at least $14L$ sites of **each** difference and $\gcd(S_i)\in\{1,2\}$. Increase $L$ if needed so $L\ge B^2$.

There are auxiliary random bridges and a bad event $\mathcal E$ satisfying

$$
 \Pr(\mathcal E)=O_{D,M}\!\left(\frac{(N+1)^3(L+1)^2}{n}\right)=o(1).
$$

On $\mathcal A\setminus\mathcal E$, the graph $G$ contains a simple cycle of length exactly $P$. Probability is over both walks and bridges. In particular $\Pr(\mathcal A)>\Pr(\mathcal E)$ suffices for existence. The lemma requires no uniform success probability of the bridges given a specific realization of the three walks.

**Choosing disjoint sites from successful times.** Suppose every required difference has at least $\alpha T$ successful times with fixed $\alpha>0$, allowing the corresponding pieces to overlap initially. Each success is rooted at a vertex of the traversed simple short path, and the walk strictly avoids the entire piece before and after that traversal. Thus each such root is visited only once in the entire walk. Count by occurrence time of the root, counting a type at most once per root even if several alternatives realize the same difference. Suppose each piece lies in the radius-$M$ ball about its root. After selecting a root discard all candidates within distance $2M$, making the selected pieces disjoint. At most $b_{2M}=\max_x|B_{2M}(x)|$ roots of **any fixed type** are discarded per choice. With $s\le B$ types choose $\lfloor\alpha T/(2s b_{2M})\rfloor$ roots for each in turn. At most $\alpha T/2$ are discarded in any one type, so each quota can be met. This retains $\Omega(T)$ sites per type. If the original count includes the first $2L$ times subtract them first. Since $T/L\to\infty$, decreasing the linear constants suffices and each type eventually exceeds $14L$.

## Sampling bridges before choosing prefixes

Sample two bridges between the starts, from $X^1_0$ to $X^2_0,X^3_0$. For $j=2,3$ and each pair of integers $T+L<s,t\le N$ also prepare a bridge from $X^1_s$ to $X^j_t$. Given the three walks sample these bridges independently, each a $2L$-step walk conditioned on its endpoints. The mixing lower bound guarantees positive probability for the conditioning event. Presampling is only for the probability argument. At most $2(N+1)^2$ terminal bridges are needed. Only two corresponding to the three chosen prefixes will be used.

For fixed endpoints $u,v$, the density of the first $L$ steps of a bridge relative to a free walk from $u$, with the first half ending at $w$, is

$$
 \frac{K^L(w,v)}{K^{2L}(u,v)}\le2.
$$

Symmetry gives the same bound on the reversed second half. Write $b_r=\max_x|B_r(x)|$.

**Among the three walks.** For two times on the same walk separated by more than $L$, the probability of equal positions is at most $4/(3n)$ per pair. The total probability of such repetition among all three walks is at most $4(N+1)^2/n$. On distinct walks positions at any pair of times are independent uniform vertices, so at further cost $3b_{2M}(N+1)^2/n$ exclude any pair of points within distance $2M$ on different walks. This also separates the alternative arcs of the three walks.

**Bridges and walks.** Require initial bridges to avoid every ball $B_M(X^i_j)$ for $j>L$ on each walk. For a terminal bridge with an endpoint from walk $i$ at time $s_i$, require avoidance of that walk's balls at all $j<s_i-L$. For the third walk not used by this bridge require avoidance of its balls at every time.

Check one half-bridge and one time within it at a time. Given the walks use the density bound $2$ above to compare with a free walk from the corresponding endpoint of that half-bridge, taking independent steps. If the test position comes from the same original walk, the time gap exceeds $L$, so given the endpoint its point masses are at most $4/(3n)$. This holds forward and backward, using stationarity and reversibility for the backward direction. If the position is on another walk it is uniform and independent of the free half-bridge. Thus each hit probability is at most $8b_M/(3n)$. Sum over all bridges, $L+1$ times in each half and at most $N+1$ times in each of the three original walks. This gives

$$
 32 b_M\bigl((N+1)^2+1\bigr)(N+1)(L+1)/n .
$$

Avoiding whole balls keeps the two connecting networks away from every vertex of the alternative paths.

**Initial and terminal bridges.** Fix an initial bridge and one terminal bridge at specified times. The three starts are independent uniform vertices. Given them, the terminal endpoints come from different walks at times greater than $L$. Thus the joint law of these five labeled endpoints has density at most $(4/3)^2$ relative to five independent uniform points. Under this reference law the two conditional bridges are independent. A conditional bridge with independent uniform endpoints has full trajectory density $1/(nK^{2L}(u,v))\le3/2$ relative to a free stationary $2L$-step walk. Two independent free stationary walks have equal positions at a fixed pair of times with probability $1/n$. Thus the original bridges collide at specified times with probability at most $(4/3)^2(3/2)^2/n=4/n$. The union bound gives

$$
 16(N+1)^2(2L+1)^2/n .
$$

Bridges at the same end may meet. The sum of the four terms above gives the claimed bad-event bound. Substituting $N=(5P+1)(L+1)$ gives $O_{D,M}(P^3(L+1)^5/n)=O_{D,M}(P^3\log^5 n/n)=o(1)$. For $P\le n^{1/3}/\log^2 n$ this is at most $O_{D,M}(1/\log n)$. These union bounds precede random prefix selection and avoid applying mixing at a conditioned stopping time.

## Trimming and connecting three paths

Exclude all the bad events above. In any prefix of a walk label the vertices on the loop-erased path by their last visit times. The start label is at most $L$ and consecutive labels differ by at most $L+1$, so a time prefix of length $N$ has at least $(N-L)/(L+1)$ edges after loop erasure. Adding one step can increase the loop-erased length by at most one. Thus each walk has a first time $s_i$ at which its erased length equals $m$, with $s_i\ge m>T+2L$. Write $Q_i$ for these three simple prefix paths.

Every early short arc surviving to the end is already in $Q_i$. Indeed if an actual step taken by time $T$ is later erased, it can return to the final loop-erased path on a new visit only by revisiting its endpoints. After $T+L$ no vertex visited through time $T$ can be revisited. Thus by $s_i$ the ultimately surviving early steps have been retained. Each short arc vertex is visited in $[2L+1,T]$. With no revisits separated by more than $L$, its last visit in this prefix is strictly after $L$ and at most $T+L<s_i-L$.

Let $U$ be the union of the two initial bridges and $V$ the union of terminal bridges selected by $(s_1,s_2)$ and $(s_1,s_3)$. They are connected, have at most $4L$ edges each and are vertex-disjoint. On each $Q_i$, only the initial $L$-step window may meet $U$ and only the terminal $L$-step window may meet $V$. Each window occupies at most $L$ edges of the erased path. For the retained vertices the last visit labels are strictly increasing, at most $L$ in the first window and at least $s_i-L$ in the last.

On $Q_i$ take its last contact $a_i$ with $U$ and first contact $b_i$ with $V$. Retain the subpath between them. Each retained path has length in $[m-2L,m]$ and interior avoiding both networks. The three are disjoint. They retain the actual short arcs and the networks miss their alternatives since the marking times lie in $(2L,T]$. In $U,V$ choose minimal subtrees joining the three $a_i$ and the three $b_i$ respectively. Three marked points in a tree have a unique median and their paths to it meet only there. If the median is itself marked the corresponding tree arm has length zero. The two trees and three retained paths therefore form three internally disjoint simple paths between the medians.

Close any pair of these paths. The retained segments have at least $2m-4L$ edges together and the two tree connections contribute at most $8L$ edges. All three simple cycle lengths therefore lie in

$$
 [2m-4L,\,2m+8L]=[P-14L,\,P-2L] .
$$

At least two of the lengths of the median-to-median paths have the same parity, so some cycle is even. Denote its length by $c$.

## Reaching the target on one retained path

Use the difference set $S=S_i$ of either retained path of this even cycle. Put $g=\gcd S\in\{1,2\}$. Since $P,c$ are even, $d=(P-c)/g$ is an integer with $L\le d\le14L$. Divide the elements of $S$ by $g$ to get a set $A$ with maximum at most $B$ and gcd one. Let $a=\min A$. On residue classes modulo $a$, allow addition of any element of $A$ at each step. These generators span the whole group and every inverse in a finite group is a nonnegative multiple of its element, so every class is reachable from zero. Take a shortest path to the class of $d$. It uses at most $a-1$ steps with total $w\le(a-1)B\le B^2\le d$. Add $(d-w)/a$ copies of $a$ to represent $d$ as a sum of elements of $A$. All terms are positive so there are at most $d\le14L$ terms.

At least $14L$ sites of each difference are available on this path. At the selected sites replace the whole short segment by the longer path with the same ends. Common internal vertices of the two paths are first removed with the short path and then occur once each in the order of the alternative. Each alternative has interior avoiding the trace of the same walk outside the segment, the other two walks and both networks. Different sites have disjoint vertex sets. Thus simultaneous replacement preserves simplicity and gives length $c+gd=P$. ∎

## Sampling bridges after a mixing delay raises the upper endpoint to square-root order

**Strengthened conclusion.** With the fixed parameters of the main theorem there are constants $C,c>0$ and an order threshold such that every even integer in $[C\log n,c\sqrt n]$ is a cycle length. We show that along any subsequence of violations with even target $P$ satisfying
$$
  P/\log n\longrightarrow\infty,\qquad P/\sqrt n\longrightarrow0,
$$
we can still construct a simple cycle of length exactly $P$. Below $K_0$ is a constant multiplier of walk duration, and $K$ still denotes the transition matrix. [Main theorem, local pieces and window counts](eg64-expander-exact-cycles.en.md)

### Two deterministic observation intervals

Along the locally convergent subsequence of the main theorem fix the piece size bound $M$, increment set $S$ and $\mu_s>0$ for every $s$. Take $s_0\in S$ and an integer $K_0>64/\mu_{s_0}$. Set $N=K_0P$, $T=\lfloor P/10\rfloor$ and $m=P/2-7L$. Then $N^2/n=o(1)$. Use the following two deterministic observation intervals on each of three independent stationary walks.

* In $2L<i<T-M$ require at least $c_0P$ full successes for each $s\in S$, where $c_0>0$ may depend on the subsequence.
* In $\lceil N/2\rceil\le i\le\lfloor3N/4\rfloor$ require at least $\mu_{s_0}N/32$ full successes for $s_0$ alone.

Both interval lengths tend to infinity. The main theorem's fixed-window variance estimate applies to both. In extending a fixed window to the full $N$-step trace, the expected fraction of failures is at most an arbitrarily small constant, obtainable by enlarging the fixed window, plus $O_{D,M}(N^2/n)$. A union bound over both intervals, three walks and finitely many increments gives joint probability at least $9/10$ for the two requirements. The counts on the same walk need not be independent.

Every full success starts at a vertex appearing exactly once in the entire walk. The short path is simple and both traces before and after it avoid the whole piece except at the joining times of the shared endpoints. Full success also requires these traces to miss one another, so the short path survives loop erasure in every prefix after its traversal. In particular the distinct starts from the late interval are all on the loop-erased path at $N-L$, since $3N/4+M<N-L$. That path has at least $\mu_{s_0}N/32-1>m$ edges. One more step can increase the erased length by at most one, so it has reached $m$ exactly before this time.

In the early interval choose sites of each increment with all pieces vertex-disjoint. Each piece lies inside the $M$-ball of its start and starts are distinct. Each selection excludes at most $b_{2M}=\max_x|B_{2M}(x)|$ starts among the candidates of any other type or of its own type. Choosing for each type successively retains at least $\lfloor c_0P/(2|S|b_{2M})\rfloor$ sites per type. As $P/L\to\infty$, each type can retain $18L$ sites.

### Walking $L$ steps after each of three bounded stopping times

Independently on each walk let $\sigma_i$ be the first time its erased length reaches $m$, capped at $N-L$. Use this bounded stopping time whether or not $m$ has been reached before the cutoff. Put $Y_i=X^i_{\sigma_i+L}$. Sample the two initial bridges as before from the three starts. Their union is a connected network $U$ of at most $4L$ edges.

Given the three prefixes through their respective $\sigma_i$ and the two initial bridges, the strong Markov property and independence of the walks make the three $Y_i$ conditionally independent, with each point probability at most $4/(3n)$. This applies the strong Markov property separately at the three stopping times. The extra randomness of the initial bridges depends only on the three starts. Given also $Y_1,Y_2,Y_3$, independently draw two conditional bridges of length $2L$ from $Y_1$ to $Y_2,Y_3$ respectively. For either, given only the stopped prefixes and the initial bridges, its trajectory density relative to a free stationary $2L$-step walk is at most
$$
  (4/3)^2\,\frac32 .
$$
Indeed the conditional density of its endpoint pair relative to two independent uniform points is at most $(4/3)^2$. A conditional bridge with independent uniform endpoints has density $1/(nK^{2L}(u,v))\le3/2$ relative to the stationary walk.

Under this conditioning, the $M$-neighborhoods of the three stopped prefixes and the vertex set of $U$ are determined. Their union has size at most $3(N+1)b_M+4L+1$. Thus the probability of either final bridge hitting it is $O_{D,M}(NL/n+L^2/n)$. The final bridges may meet each other and the three extensions from the stopping times. The estimate has not conditioned on successful adjustment, attainment of the target length or any future-dependent event.

Also exclude the following bad events at deterministic times.

1. On the same full $N$-step walk two times separated by more than $L$ have positions at graph distance at most $2M$, or two positions on distinct walks have distance at most $2M$. Mixing, stationarity and independence give total probability $O_{D,M}(N^2/n)$.
2. An initial bridge hits the $M$-ball of any walk at any time $j>L$. By the half-bridge density estimate above, the hit probability per bridge-time and walk-time pair is at most $8b_M/(3n)$ and the total probability is $O_{D,M}(NL/n)$.

The combined probability of all bad events is $o(1)$. Thus the three walks and bridges have a joint realization in which both observation intervals succeed without any of these collisions.

### Lengths and quantifiers

Each stopped prefix now has loop erasure $Q_i$ of length exactly $m$, with $\sigma_i\ge m>T+2L$. Let $V$ be the union of the three $L$-step extensions from $X^i_{\sigma_i}$ to $Y_i$ and the two final bridges. It is connected with at most $7L$ edges. An extension can meet only the final $L$-step window of its own prefix and misses the other two prefixes. It also avoids the entire $M$-balls of the early retained sites. The initial bridges miss the extensions and the final bridges miss the initial bridges, so $U,V$ are disjoint. The final bridges avoid the entire $M$-neighborhood of the stopped prefixes. These conditions together ensure $V$ and $U$ avoid all alternatives of the three prefixes.

Trim each $Q_i$ from its last contact with $U$ to its first with $V$ as before. At most $L$ edges are removed at either end, leaving all early adjustment sites in the middle. Take minimal trees linking the three marked points at each end. This gives three internally disjoint paths with common ends. Close two branches of lengths of the same parity to an even cycle of length $c'$ satisfying
$$
  P-18L=2m-4L\le c'\le2m+11L=P-3L.
$$
On either main path use the residue construction above to represent $P-c'$. It is even and lies between $3L$ and $18L$, so $18L$ sites per increment suffice. Switching to the alternatives gives a simple cycle of length exactly $P$.

Finally if no uniform $C,c,n_0$ exist, at step $j$ take $C=j,c=1/j$ and increasing order thresholds. The resulting sequence of violations with missing even lengths satisfies $P/\log n\to\infty$ and $P/\sqrt n\to0$, contradicting the subsequence argument. This does not require an explicit uniform lower bound for the local limit probabilities $\mu_s$ in advance. ∎
