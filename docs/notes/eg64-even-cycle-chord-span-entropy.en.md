# The span entropy of chords selected on an even cycle must grow

[中文原文](eg64-even-cycle-chord-span-entropy.zh.md) · [Catalogue](../library.en.md#n117) · [Lean scope](../lean.en.md)

> Written and computational evidence. No complete Lean proof is claimed.

Let $C_i$ be even cycles of lengths $n_i\to\infty$ in finite simple graphs. At every vertex of $C_i$ except $o(n_i)$ vertices select one incident chord. The same chord may be selected at both ends, and a vertex may be the target of several selections. On each cycle count spans by their starting vertices among the vertices making selections. List the frequencies in nonincreasing order $p_{i1},p_{i2},\ldots$, padding with zeros. The same rank can correspond to entirely different spans on different cycles.

**Theorem.** If these frequencies satisfy

$$\lim_{J\to\infty}\limsup_{i\to\infty}\sum_{j>J}p_{ij}=0,$$

then for all sufficiently large $i$ the undirected union of $C_i$ and the selected chords contains a simple cycle of power-of-two length. Thus in any such sequence without power cycles the Shannon entropy of the selected spans

$$H_i=\sum_{j:p_{ij}>0}p_{ij}\log(1/p_{ij})$$

must tend to infinity. This holds for every allowed choice. In particular, if arbitrarily large cubic Hamiltonian counterexamples exist, the span entropy of the complementary matching must tend to infinity for every choice of Hamiltonian cycle.

The numerical tightness result used below relies on a finite check of distance layers on at most 26 vertices. The entropy argument itself is written.

For the entropy corollary use $p_{ij}\le1/j$, so $\sum_{j>J}p_{ij}\le H_i/\log(J+1)$. An infinite subsequence with uniformly bounded entropy would satisfy the tail condition. This condition also allows unbounded entropy.

## Placing displacements of each rank on the same limiting system of tracks

Suppose a sequence has no power cycle. Pass to a subsequence on which each $p_{ij}$ tends to $p_j$. The tail condition and vanishing proportion of omissions give $\sum_jp_j=1$. Retain all ranks with $p_j>0$. For each such $j$ its span $a_{ij}$ eventually exists. Pass to a diagonal subsequence on which each such span either stabilizes at an integer or tends to infinity. Call these finite and divergent displacements, respectively.

If all retained ranks have finite displacement, given $\varepsilon>0$ choose finitely many retained ranks of total mass greater than $1-\varepsilon/2$. Their stabilized spans have a common numerical bound. Thus all but fewer than $\varepsilon n_i$ vertices have a selected chord of span at most that bound. By the [numerical tightness theorem for shortest chords](eg64-even-cycle-tight-numeric-spans.en.md), the selected chords and the even cycle already contain a power cycle. Hence assume some retained displacement diverges.

Use as formal centers all finite integer combinations of the directed displacements $\pm a_{ij}$ of retained ranks, including zero. This is a countable set and every fixed expression is defined in all sufficiently late graphs. In earlier graphs temporarily fill in absent ranks by zero displacement, which does not change the limit of any fixed finite group of coordinates. Pass to a further diagonal subsequence on which the difference of any two formal centers modulo $n_i$ either stabilizes at a fixed signed integer or has cyclic distance tending to infinity. Centers differing by a stable integer belong to a common track. Each track has the usual integer coordinates and edges between consecutive integers. Align the formal centers of the track according to their stable differences. Fixed finite windows in finitely many distinct tracks are vertex-disjoint in all sufficiently late graphs. A chord of finite displacement stays on its track. A divergent one leads to another track.

Choose one common uniform root in each original graph. At every formal center and every integer coordinate simultaneously record the directed span rank selected at that position. Record a star where no chord is selected. Use a compact alphabet of all signed ranks, the star and one point at infinity to take a weakly convergent subsequence of distributions. Since each observed position is uniform on the original cycle, the limiting marginal of the unsigned rank at each position is $(p_j)_j$, with zero probability of a star or infinity. Intersecting over countably many positions, almost surely every vertex actually selects a retained rank. Earlier identifications of identical positions also hold everywhere almost surely. For each choice add an undirected edge to its actual target. To realize an edge one need only read a specified symbol at the end making the choice.

The joint distribution is invariant under simultaneous integer shifts on all tracks. The event that the origin of the main track selects a divergent displacement has positive probability. Take an ergodic decomposition and a typical component giving this event positive probability, still satisfying all the preceding almost sure conditions and supported on the support of the original measure. Apply the pointwise ergodic theorem to the countably many finite cylinders. Almost surely every finite collection of specified choices occurring in the sample has positive asymptotic frequency under common forward shifts. The main track also has an edge reaching another track. Any such finite choices and their geometric identifications can be transferred to sufficiently late original graphs. Thus any actual finite power cycle in the limit is a contradiction. All tracks use a single joint sample. [Pointwise ergodic theorem](https://www.tamuz.caltech.edu/teaching/ma144a/lectures.pdf#page=71)

## Only two tracks covering one another can remain

Apply the [two local constructions for a fixed number of types](eg64-even-cycle-span-cover.en.md). We explain why they still apply to countably many ranks.

Suppose a track has both a chord on itself and an edge to another track. Let $g$ be the greatest common divisor of the savings obtained by same-track chords on finite intervals. Each such chord has finite integer length, and finitely many positive savings suffice to witness $g$. The proof about residues at the ends uses only an inclusion-minimal chord, the length formula for two crossing chords and the fact that every vertex is incident to a chord. These hypotheses also hold for unbounded finite integer spans. Specifically, for $g=4$ every same-track chord has an interior vertex with no same-track chord. For $4\mid g$ and $g>4$, a position specified by $g$ inside a minimal chord cannot have a same-track chord. In either case choose a definite external displacement label at this position. For $4\nmid g$ we may close at any external edge. If an edge was chosen by its opposite end, record its symbol at the formal center coordinate of that end. The selected witnesses and the two end patterns require only finitely many choices and thus have positive asymptotic frequencies. The same directed label yields exactly the same displacement in a given finite graph. Take the first suitable right endpoint beyond $T/2+\sqrt T$. The required interior saving tends to infinity and is $o(T)$. We can still select enough copies of each witness in separated subintervals to close at the exact power length $T$.

If one track has edges to two distinct external tracks, fix one actual directed label for each external track. Use one label to close at both ends and the other to route disjoint intervals of the middle arc via the third track, adding two steps each time. Occurrences of each label have positive frequency. The number of other ranks is immaterial.

Thus in almost every sample all chords of the main track go to a single external track $Y$, and all chords of $Y$ go to the main track. Naming the track does not introduce a nonstationary random origin. For each fixed candidate $Y$ the event that the two tracks are joined only to one another with full coverage on both sides is invariant under common integer shifts. There are countably many candidates. Conditioning on any such event of positive probability preserves stationarity of the distribution of the cross edges. Their offsets between the two integer tracks are finite integers, possibly unbounded in absolute value. By the [stationary two-track edge cover theorem](bounded-offset-bipartite-edge-cover.en.md) there is almost surely a finite power cycle. Every edge is certified by an actual chord symbol, so finitely many cylinder conditions suffice to transfer it to the original graphs. This contradiction proves the theorem. ∎
