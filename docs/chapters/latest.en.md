# §§6.89–6.94 · Matching chords, marks and diameter four

[中文](latest.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§6.79–6.88](networks.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

<a id="sec-6-89"></a>

## 6.89. A 2-factor in a cubic graph and chords of a single span

Orient a 2-factor in a cubic graph. Write $T$ for its successor permutation and $M$ for the complementary matching involution. Set $B=MTM$ and $U=B^{-1}TB$. If $U$ and $T$ commute pointwise at four consecutive vertices of a factor cycle, there is a 4-, 8- or 16-cycle. Three consecutive commuting positions cannot force any uniformly bounded power length. If matching chords of one fixed span cover more than two thirds of the vertices of any factor cycle, there is again a 4-, 8- or 16-cycle. Equality can occur at span two while avoiding all power lengths below any prescribed bound.

On an even cycle of length $L\ge10$ let $z$ count vertices covered by specified matching chords of span five. In the absence of 4-, 8- and 16-cycles every even integer from $L-4\max(0,z-L/2)$ to $L$ is a simple cycle length. In particular $z\ge5L/8$ suffices for a power cycle. The four-position and span results include finite checks. [Four positions and sharpness](../notes/eg64-dec10-projection.en.md) · [Two positions in the two-layer case](../notes/eg64-dec10-local-squares.en.md) · [Density of one span](../notes/eg64-dec10-span-density.en.md) · [Span five and even lengths](../notes/eg64-dec10-span-five.en.md)

For span five a sharp improvement has a proof without exhaustive search. On an even cycle of length $L\ge10$, if disjoint chords of this span cover at least half the vertices, the cycle and these chords already contain a 4-cycle, an 8-cycle or a cycle whose length is the largest power of two at most $L$. For infinitely many $L$, covering just five vertices fewer than $L/2$ can miss all power cycles. These partial graphs have degree-two vertices. For any fixed span at least eight, additionally excluding length 32 improves the coverage upper bound from $2/3$ to $2/3-1/6228$. [Half the vertices and examples](../notes/eg64-dec10-span-five-half.en.md) · [Equality and stability by span](../notes/eg64-dec10-span-equality.en.md)

There is also an **exact minimum chord count** at span five for every even $L\ge10$, with examples one chord below each positive threshold. At $L=18,20,22,24$ the thresholds are respectively $4,1,4,3$ chords. The proof uses only the circular order of the chords. [Four formulas and sharp examples](../notes/eg64-dec10-span-five-exact.en.md)

<a id="sec-6-90"></a>

## 6.90. Distinct outside neighbors on induced paths

In a minimum-order counterexample choose any disjoint six-vertex segments of an induced linear forest. Even after forbidding up to two vertices outside the forest one can choose an edge from each segment to the outside so that all external ends are distinct and allowed. Project each half-segment together with preselected external neighbors of its ends to a four-edge path, then use the edge bound for 2-degenerate graphs and Hall's theorem. For each fixed length a sufficiently large minimum counterexample also contains linearly many such induced paths with no edges between them. Whether the external ends can be joined into the desired simple cycle is unresolved. [External neighbors and path packings](../notes/eg64-dec10-paths.en.md)

<a id="sec-6-91"></a>

## 6.91. Terminal path length differences and large girth

Keep the degree and 2-connectivity-after-completion hypotheses of §6.88 for a two-terminal network. Neither minimality nor exclusion of power cycles is needed. Let $q$ be the difference between the longest and shortest actual terminal path lengths. Published theorems relating treewidth to long terminal paths and girth give the explicit bound $2^{\lfloor(g-1)/2\rfloor}\le4\mathrm e(g+1)(32q+81)$ on ordinary girth $g$. More generally, after arbitrary edge deletions there is a quantitative restriction involving the remaining average degree and the original length difference. In particular a network on $N$ vertices has $\Omega(N/\log(q+2))$ edge-disjoint cycles of length $O(\log(q+2))$ without a maximum degree bound. Their individual lengths are not specified. [Tree decompositions of rings and packing](../notes/eg64-dec10-terminal-girth.en.md)

<a id="sec-6-92"></a>

## 6.92. Cubic vertex components and girth in a minimum counterexample

Minimize order and then edge count. Let $n$ be the order, $g$ the girth and $h$ the number of vertices of degree at least four. Then **$(5g-3)h\le(g+1)n$**. Removing any component induced by the cubic vertices must bring some high vertex down to degree at most two, so this component together with that high vertex contains a cycle. In the triangle-free case $h\le3n/11$. Equality forces disjoint pentagons covering exactly $10n/11$ vertices with the remaining vertices forming an independent set of degree-four vertices. All possible connections at equality have not been excluded. The inequality alone gives no restriction on cubic counterexamples. [Girth inequality and local examples](../notes/eg64-degree-three-components-girth.en.md) · [Pentagons at equality](../notes/eg64-pentagons-at-the-degree-bound.zh.md)

<a id="sec-6-93"></a>

## 6.93. Two marked distances in trees and largest orbits of 2-groups

Let every leaf of a nontrivial finite tree carry both marks $F,D$, and every degree-two vertex at least one mark. Then two distinct $F$ vertices are at distance one or three, or two distinct $D$ vertices are at distance $2^j-2$ for some $j\ge2$. Removing leaves and suppressing degree-two vertices in one bipartition class would otherwise give a smaller counterexample. Each of the $D$ distances is individually necessary. [Written proof and examples at each distance](../notes/eg64-dec10-two-mark-tree.en.md)

Let a finite 2-group act by automorphisms of a graph of minimum degree at least three with no power cycle. Use the vertex orbits of maximum size as vertices and keep adjacency between distinct such orbits. Every connected component of this simple graph contains three internally disjoint paths with common ends and has at least sixteen vertices. The first result uses the [two-mark cactus theorem](../notes/eg64-dec10-two-mark-all-cacti.en.md), the second a small-order search. Consequently an action with at most fifteen vertex orbits forces a power cycle at any order. For a vertex-transitive graph of order $2^a b$ with $b$ odd, this covers $b\le15$. For a connected graph with a transitive group having even-order vertex stabilizer it covers $b\le31$. At minimum degree at least four, a reduction adding at most one vertex uses the existing census through order forty to cover at most 39 orbits. [Lifts, search and the degree-four reduction](../notes/eg64-dec10-largest-orbits.en.md) · [Three orbits without enumeration](../notes/eg64-dec10-two-group-orbit-cycles.en.md) · [Involutions and separator stabilizers](../notes/eg64-dec10-separator-symmetry.en.md)

There is no Lean formalization of these results here. For arbitrary graphs it remains unresolved whether one can force two of the three path lengths to sum to a power of two. [Partial reduction for three arms of length at least four](../notes/eg64-dec10-two-mark-theta.en.md)

<a id="sec-6-94"></a>

## 6.94. Deleting an edge in a two-terminal graph of diameter four

Let a connected simple graph have at least three vertices and only the two distinct specified terminals possibly of degree below three. If adding an edge between the terminals gives diameter at most four, the original graph has a 4-, 8- or 16-cycle. Hence in a connected graph of minimum degree at least three and diameter at most four, every component after deleting any prescribed edge still contains one of these cycles. Finite proof trees for the eight terminal distances visited 24,086,452 states in total without imposing a maximum degree on the host. An independent JavaScript implementation closed all eight distances without a degree cap, visiting 19,105,880 states in total. This is a computer-assisted proof with no Lean verification here. [Theorem, completeness and reproduction commands](../notes/eg64-dec10-native-shore-d4.en.md)
