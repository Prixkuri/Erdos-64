# Frequencies of rotation and reflection labels on chords of a cycle

[中文原文](eg64-dihedral-chord-entropy.zh.md) · [Catalogue](../library.en.md#n110) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Number a simple cycle of length $n$ by $\mathbb Z/n\mathbb Z$. At some of its vertices $x$ choose one chord $xy$ and label that choice by a circle isometry with $h(x)=y$,

$$ h(z)=s z+b,\qquad s\in\{1,-1\}. $$

For $s=1$ we record an endpoint difference and for $s=-1$ an endpoint sum. Frequencies count the starting vertices making a choice. Both ends may choose the same chord and several chords may have the same destination. The graph below consists just of the original cycle edges and the undirected union of the chosen chords. Unbounded vertex degrees are allowed.

## A theorem on tightness of the frequencies

Consider a sequence of cycle lengths $n_i\to\infty$, with at most $o(n_i)$ vertices on each cycle making no choice. Rank the isometries on cycle $i$ in decreasing order of frequency of selection, with frequencies $p_{ij}$ normalized by the total number of starting vertices choosing a chord and missing ranks filled with zeros. Assume

$$ \lim_{J\to\infty}\limsup_{i\to\infty}\sum_{j>J}p_{ij}=0. \tag{1} $$

Let $a_i(w)$ be the number of starting vertices selecting a chord of span greater than $w$ divided by $n_i$.

**Theorem.**

1. If every cycle length is even, all sufficiently late graphs contain a simple cycle of power-of-two length.
2. For either parity of cycle lengths, if
   $$ \lim_{w\to\infty}\liminf_{i\to\infty}a_i(w)>0, \tag{2} $$
   then there are constants $L<\infty$, $\eta>0$ and $i_0$ for this sequence such that for every $i\ge i_0$ the graph has at least $\eta n_i$ pairwise vertex-disjoint simple cycles of a common length $2^{k_i}\le L$. The value of $k_i$ may depend on the graph.
3. If a positive proportion of cycle vertices choose reflections, meaning that the lower limit of the number of such starting vertices divided by $n_i$ is positive, then (2) holds. Thus to obtain one power cycle in sequences of mixed parity, use the first assertion on the even subsequence. On the odd subsequence positive reflection density or (2) suffices.

Uniformly bounded Shannon entropy of the isometries implies (1) since $p_{ij}\le1/j$, so the tail is at most the entropy divided by $\log(J+1)$. With rotations only, directed displacement splits any one span into at most two labels, recovering the setting of the [span frequency tightness theorem](eg64-even-cycle-chord-span-entropy.en.md). Reflections can be frequent even with very low span multiplicities. For instance the [construction with at most six chords per span](eg64-low-multiplicity-chord-obstruction.zh.md) uses just five endpoint sums.

## Viewing directed integer tracks from a common root

From any subsequence extract a further one on which each rank frequency converges to $p_j$ and the sign $s_j$ is fixed for each rank with $p_j>0$. By (1), $\sum_jp_j=1$. Keep all these positive-mass ranks. Use all finite compositions of their isometries and inverses as formal maps, including the identity. Even with infinitely many ranks there are only countably many finite words. For any fixed formal map its value on cycle $i$ is eventually defined. Write it as $g_i(z)=s_g z+b_{ig}$.

For each pair $g,g'$ of formal maps of the same sign, take a diagonal subsequence so the signed representative of $b_{ig}-b_{ig'}$ modulo $n_i$ stabilizes at an integer or diverges in absolute value. Put maps of the same sign with a stabilized integer difference on the same track. Choose a representative $g$ for each track. Let $U_i$ be a uniform cycle vertex. Integer coordinate $k$ on the representative track corresponds to the actual site

$$g_i(U_i+k)=s_gU_i+b_{ig}+s_gk.$$

Thus each track has unit path edges and advancing $U_i$ one step advances the coordinates of all tracks together by one. If label $h$ is chosen at this site, the other end is exactly $(h_i\circ g_i)(U_i+k)$. Let $g'$ represent its track. Its coordinate on that track is $k+d$, where

$$d=s_{g'}(b_{i,hg}-b_{ig'})$$

is taken modulo $n_i$ as the eventual stable integer. A single label may have different coordinate offsets for different ordered track pairs. Reflections connect tracks of opposite signs. A rotation whose displacement goes to infinity in distance from zero also connects distinct tracks.

Fixed finite windows on distinct same-sign tracks are eventually disjoint. For opposite signs the random root matters. For given centers the difference takes the form $\pm2U_i+b$ and the probability of circular distance at most $A$ is at most $2(2A+1)/n_i$. This holds because each nonempty fiber of multiplication by two modulo $n_i$ has at most two elements. A finite union still has probability $o(1)$, so in transferring a positive-probability finite track pattern back to the graphs we can discard roots creating these accidental collisions.

Jointly record the chosen ranks at every integer coordinate of every representative. Give a missing choice a separate symbol and compactify the countable labels with one point at infinity. Take a weak limit of the joint distributions. Each observed site is uniform on the original cycle. Its marginal probabilities on the retained ranks therefore sum to one, with zero limiting probability both for a missing choice and for infinity. By countable intersection almost surely every site chooses an actual edge. Adding these undirected edges by the coordinate rule gives a random graph stationary under simultaneous translation of all tracks. An edge chosen from the far end only requires reading the corresponding symbol at that end. Each particular finite edge pattern that occurs has a witness consisting of finitely many choices.

If every retained rank is a rotation of bounded numerical displacement, (1) ensures tightness of the numerical spans. For every $\varepsilon>0$ finitely many ranks of mass over $1-\varepsilon$ eventually have a common span bound. At even orders the [theorem on numerical tightness of short spans](eg64-even-cycle-tight-numeric-spans.zh.md) now gives a power cycle. If a retained rank is a reflection or a divergent rotation, the origin of the main track connects to another track with positive probability. Condition (2) ensures this latter case since bounded rotations alone give $\lim_{w\to\infty}\limsup_i a_i(w)=0$.

## Closing a cross-track edge into a finite power cycle

Choose an ergodic component in which an edge leaves the main track with positive probability, retaining the probability-one properties above and with support contained in that of the original limit measure. Apply the pointwise ergodic theorem simultaneously to the countably many finite cylinder events. In a typical sample every finite symbol pattern that actually occurs recurs with positive asymptotic frequency under the common shift. The main track also has a cross-track edge.

Use the [same-track and three-track rerouting conclusions](eg64-even-cycle-span-cover.zh.md), with applicability to countably many edge types detailed in the [countable-rank proof](eg64-even-cycle-chord-span-entropy.en.md). To check orientations, fix an actual edge from coordinate $u$ of track $A$ to coordinate $u+d$ of track $B$. A translated occurrence of the same pattern at $v$ gives a second edge to $v+d$. The corresponding intervals on both tracks have exactly the same length $v-u$ even if their directions on the original circle are opposite. We use only positive-frequency recurrence of one exact edge pattern on a fixed pair of tracks. Offsets of the label elsewhere play no role.

If $A$ has both a same-track chord and a cross-track chord, the same-track rerouting result uses finitely many intervals on $A$, retaining their ends and saving a prescribed number of steps. Go straight on $B$ and close with two anchor chords of the same type. The required hypotheses all hold here. Same-track chords have at least two steps of span, every track vertex is incident with a chord and all selected end and interior witnesses recur with positive frequency. No boundedness of same-track chord lengths is assumed. The greatest common divisor of all savings is determined by finitely many actual witnesses. If $A$ meets two different outside tracks $B,D$, apply three-track rerouting, closing on $B$ and detouring on $D$ with another fixed edge pattern. Each such detour adds exactly two steps. Both cases give a finite power cycle.

Without a power cycle in the sample, the main track can therefore connect only to one outside track $B$ at all sites. Applying the same argument to $B$ shows it can only connect back to the main track. For each fixed candidate $B$, the event that the two tracks connect exclusively to one another with complete coverage on both sides is translation-invariant. There are countably many candidates. If samples without power cycles had positive probability, condition on the corresponding event of positive probability. The retained edge set remains stationary under simultaneous translation. By the [stationary two-track edge coverage theorem](bounded-offset-bipartite-edge-cover.en.md) there is almost surely a finite power cycle, a contradiction. That theorem allows unbounded offsets and more than one partner at an endpoint.

## From one positive-probability pattern to many disjoint cycles

There are countably many types of finite cycles and finite symbol witnesses for them. Since a power cycle occurs in the ergodic component above, some fixed witnessing cylinder has positive probability $p$ under the original limit measure. Let the corresponding cycle length be $P=2^k$. In sufficiently late original cycles at least $pn_i/2$ roots realize the witness without any accidental collision of the required windows. First make the cylinder probability exceed $3p/4$, then subtract the $o(1)$ collision probability. For each such root the witness supplies an actual simple $P$-cycle.

Fix the $j$th vertex of the witness cycle. Its location as the root varies is of the form $g_i(U_i+k_j)$, a bijection of the root. Hence each original cycle vertex occurs in cycles given by at most $P$ roots. Choosing one witness cycle eliminates at most $P^2$ roots, so greedily we obtain at least $pn_i/(2P^2)$ vertex-disjoint $P$-cycles. The count depends only on the witness length and is independent of the maximum degree.

If the second assertion failed to have common $L,\eta,i_0$, we could choose an increasing subsequence in which the $j$th graph admits no packing of $n_i/j$ cycles for any one power length at most $j$. Apply the preceding extraction to it. Condition (2) ensures a cross-track edge and fixed $P,p$ contradict the choice for large enough $j$. Similarly, infinitely many exceptions in the first assertion would give after extraction a power cycle both in the numerically tight case and in the cross-track case.

Finally suppose the lower limit of the reflection proportion is $\rho>0$. By (1) choose finitely many leading ranks so that the remaining mass is eventually less than $\rho/4$. For any fixed reflection, at most $2(2w+1)$ vertices on the entire cycle are mapped within distance $w$ of themselves. Summing over the chosen ranks loses $o(n_i)$ starts for each fixed $w$, so $\liminf_i a_i(w)\ge\rho/2$, proving the third assertion. ∎

## Uniform constants for a fixed number of types and vertex deletions

For every integer $q\ge1$ and $0<\rho\le1$ there are integers $N,W,L$ and positive $\varepsilon,\eta$ depending just on $q,\rho$ with the following property. On any odd or even cycle of length $n\ge N$, suppose at least $(1-\varepsilon)n$ vertices each choose a chord with at most $q$ distinct isometries in use, and at least $\rho n$ starts have span greater than $W$. Then there are at least $\eta n$ vertex-disjoint power cycles of a common length at most $L$.

Otherwise take $N=W=L=j$, $\varepsilon=\eta=1/j$ successively and choose counterexamples. This gives a sequence satisfying (1) and (2) while violating the second assertion. If instead at least $\rho n$ starts choose reflections, first take the above constants for $\rho/2$, then increase $N$ to ensure $2q(2W+1)\le\rho n/2$. In both versions, after deletion of any at most $\eta n/2$ vertices each deleted vertex hits at most one selected cycle. At least $\eta n/2$ power cycles of the same length remain.

At even orders when only one power cycle is required, no cross-track proportion hypothesis is necessary. For each fixed $q$ there are $\varepsilon_q>0$ and $N_q$ such that for $n\ge N_q$ coverage of at least $(1-\varepsilon_q)n$ vertices by at most $q$ isometries suffices. Otherwise a sequence of counterexamples with the missing proportion tending to zero would contradict the first assertion directly. The bounded cycle lengths and vertex deletion conclusions above use a positive-frequency finite witness in the cross-track case.
