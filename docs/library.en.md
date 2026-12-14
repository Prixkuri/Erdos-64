# Technical notes and proofs

[中文](library.zh.md) · [Archive](../README.md) · [Chapters](index.en.md) · [Lean scope](lean.en.md) · [Statement comparison](fidelity.en.md) · [Computations](computations.en.md)

All 469 notes have full Chinese texts. N001–N148 also have full English versions. The 14 main chapters, formal statement comparisons and verification guides are bilingual. For notes available only in Chinese, the English catalogue uses descriptive file names and links to the original. Numbers follow filename order and are stable across topics.

A status refers to the principal claim of a note. A formal input alone does not verify its further consequences. A corollary needs the stated specialization of an existing theorem. Numbered evidence links lead to the relevant entries among 79 comparisons with the actual Lean types. Several notes may concern the same result.

[Notes with Lean coverage](#lean-notes) · [Browse topics](#topics)

| Evidence | Notes |
| --- | ---: |
| Main claim in Lean | 11 |
| Corollary of a Lean theorem | 2 |
| Partial Lean | 27 |
| Written | 286 |
| Written and computational | 129 |
| Conditions or limitations | 12 |
| External comparison | 2 |

<a id="lean-notes"></a>

## Notes with corresponding Lean statements

**Main claim in Lean**

[N123](#n123) · [N125](#n125) · [N127](#n127) · [N301](#n301) · [N316](#n316) · [N334](#n334) · [N361](#n361) · [N415](#n415) · [N431](#n431) · [N432](#n432) · [N445](#n445)

**Corollary of a Lean theorem**

[N311](#n311) · [N314](#n314)

**Partial Lean**

[N005](#n005) · [N011](#n011) · [N014](#n014) · [N017](#n017) · [N025](#n025) · [N029](#n029) · [N030](#n030) · [N124](#n124) · [N129](#n129) · [N245](#n245) · [N288](#n288) · [N305](#n305) · [N308](#n308) · [N318](#n318) · [N327](#n327) · [N335](#n335) · [N359](#n359) · [N364](#n364) · [N382](#n382) · [N393](#n393) · [N394](#n394) · [N402](#n402) · [N416](#n416) · [N422](#n422) · [N442](#n442) · [N443](#n443) · [N444](#n444)

<a id="topics"></a>

## Topics

| Topic | Notes |
| --- | ---: |
| [Short cycle covers and polygon factors](#topic-f) | 35 |
| [Small thetas, three ports and triangle expansions](#topic-t) | 7 |
| [Girth, local structure and packings](#topic-g) | 42 |
| [Expansion, random walks and exact cycle lengths](#topic-e) | 21 |
| [Degrees, edge counts and reductions](#topic-d) | 18 |
| [Bipartite graphs, projections and parity](#topic-b) | 11 |
| [Apex vertices and boundary matrices](#topic-a) | 17 |
| [Odd cycles, factors and matchings](#topic-o) | 28 |
| [Separators, end blocks and small shores](#topic-k) | 38 |
| [Terminal paths, rerouting and length spectra](#topic-p) | 45 |
| [Two-terminal networks, weighted bases and gluing](#topic-n) | 15 |
| [Common hubs, templates and periods](#topic-u) | 8 |
| [Planarity, surfaces and genus](#topic-s) | 20 |
| [Treewidth, minors and linear orders](#topic-w) | 12 |
| [Two matched cycles and permutations](#topic-m) | 40 |
| [Hamilton cycles and chord spans](#topic-h) | 26 |
| [Automorphisms, orbits and transitive graphs](#topic-y) | 19 |
| [Marked trees, cacti and thetas](#topic-r) | 17 |
| [Graph covers, groups and monodromy](#topic-c) | 35 |
| [Diameter, distance layers and equal-depth trees](#topic-l) | 10 |
| [Constructions, certificates and external comparisons](#topic-x) | 5 |

<a id="topic-f"></a>

## Short cycle covers and polygon factors

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n003"></a>N003 | [A power-of-two length lemma for binary choices on a cycle](notes/alternating-hex-lengths.en.md) | Written |
| <a id="n017"></a>N017 | [Cubic graphs with every edge on a hexagon](notes/cubic-hexagon-edge-cover.en.md) | Partial Lean [06](fidelity.en.md#f06) |
| <a id="n020"></a>N020 | [A simple quotient of a decagon factor suffices in a cubic bipartite graph](notes/decagon-factor-simple-bipartite.en.md) | Written |
| <a id="n021"></a>N021 | [The hexagon boundary of the thirteen-vertex defect piece](notes/defect-thirteen-boundary.en.md) | Written and computational |
| <a id="n022"></a>N022 | [Adding a thirteen-vertex piece with one internal bivalent vertex to the four-type gluing theorem](notes/defect-thirteen-ports.en.md) | Written and computational |
| <a id="n023"></a>N023 | [The thirteen-vertex piece at a triangular end of the only uncovered edge](notes/defect-triangle-core-classification.en.md) | Written and computational |
| <a id="n136"></a>N136 | [How many pentagons allow independent path changes on one simple cycle?](notes/eg64-five-cycles-spqr.en.md) | Written |
| <a id="n169"></a>N169 | [Long polygon factors with sparse unexpanded vertices (Chinese)](notes/eg64-long-polygon-factors-with-sparse-unexpanded-vertices.zh.md) | Written |
| <a id="n325"></a>N325 | [Heptagon factor turns (Chinese)](notes/heptagon-factor-turns.zh.md) | Written and computational |
| <a id="n326"></a>N326 | [Hexagon cover odd core (Chinese)](notes/hexagon-cover-odd-core.zh.md) | Written |
| <a id="n327"></a>N327 | [Hexagon double cover (Chinese)](notes/hexagon-double-cover.zh.md) | Partial Lean [05](fidelity.en.md#f05) |
| <a id="n328"></a>N328 | [Hexagon factor logarithmic (Chinese)](notes/hexagon-factor-logarithmic.zh.md) | Written |
| <a id="n331"></a>N331 | [Hexagons over a base (Chinese)](notes/hexagons-over-a-base.zh.md) | Written and computational |
| <a id="n341"></a>N341 | [Intersecting pentagons (Chinese)](notes/intersecting-pentagons.zh.md) | Written and computational |
| <a id="n344"></a>N344 | [Isolated hexagon edge defects (Chinese)](notes/isolated-hexagon-edge-defects.zh.md) | Written and computational |
| <a id="n359"></a>N359 | [Mixed hexagon theta gluing (Chinese)](notes/mixed-hexagon-theta-gluing.zh.md) | Partial Lean [06](fidelity.en.md#f06) |
| <a id="n360"></a>N360 | [Mixed polygon periodic (Chinese)](notes/mixed-polygon-periodic.zh.md) | Written |
| <a id="n369"></a>N369 | [Nonagon factor fans (Chinese)](notes/nonagon-factor-fans.zh.md) | Written and computational |
| <a id="n374"></a>N374 | [Odd prism hexagon theta gluing (Chinese)](notes/odd-prism-hexagon-theta-gluing.zh.md) | Written |
| <a id="n392"></a>N392 | [Pentagon cluster aab (Chinese)](notes/pentagon-cluster-aab.zh.md) | Written and computational |
| <a id="n393"></a>N393 | [Pentagon cluster reset (Chinese)](notes/pentagon-cluster-reset.zh.md) | Partial Lean [04](fidelity.en.md#f04) |
| <a id="n394"></a>N394 | [Pentagon factor (Chinese)](notes/pentagon-factor.zh.md) | Partial Lean [03](fidelity.en.md#f03) |
| <a id="n395"></a>N395 | [Pentagon factor min degree (Chinese)](notes/pentagon-factor-min-degree.zh.md) | Written and computational |
| <a id="n396"></a>N396 | [Pentagon two step faces (Chinese)](notes/pentagon-two-step-faces.zh.md) | Written |
| <a id="n397"></a>N397 | [Pentagons with a repeated port (Chinese)](notes/pentagons-with-a-repeated-port.zh.md) | Written |
| <a id="n398"></a>N398 | [Periodic strips (Chinese)](notes/periodic-strips.zh.md) | Written |
| <a id="n403"></a>N403 | [Polygon factor girth (Chinese)](notes/polygon-factor-girth.zh.md) | Written and computational |
| <a id="n408"></a>N408 | [Prism twelve ports (Chinese)](notes/prism-twelve-ports.zh.md) | Written and computational |
| <a id="n411"></a>N411 | [Quotient local cycle rank (Chinese)](notes/quotient-local-cycle-rank.zh.md) | Written |
| <a id="n414"></a>N414 | [Rooted triangle hexagon cores (Chinese)](notes/rooted-triangle-hexagon-cores.zh.md) | Written and computational |
| <a id="n430"></a>N430 | [Single cover hexagon decomposition (Chinese)](notes/single-cover-hexagon-decomposition.zh.md) | Written and computational |
| <a id="n436"></a>N436 | [Sparse pentagon clusters (Chinese)](notes/sparse-pentagon-clusters.zh.md) | Written and computational |
| <a id="n437"></a>N437 | [Spectral deletion (Chinese)](notes/spectral-deletion.zh.md) | Written and computational |
| <a id="n446"></a>N446 | [Three ordinary hexagons (Chinese)](notes/three-ordinary-hexagons.zh.md) | Written and computational |
| <a id="n447"></a>N447 | [Three ordinary hexagons girth six (Chinese)](notes/three-ordinary-hexagons-girth-six.zh.md) | Written and computational |

[Back to topics](#topics)

<a id="topic-t"></a>

## Small thetas, three ports and triangle expansions

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n052"></a>N052 | [At least three edges cross any clique partition of the original singletons after three-port contraction](notes/eg64-cliques-of-singletons-in-three-port-contractions.en.md) | Written |
| <a id="n058"></a>N058 | [Four-cycles remaining after triangle contractions in cubic graphs](notes/eg64-cubic-quotient-squares.en.md) | Written |
| <a id="n139"></a>N139 | [Long paths and the space of bounded cycles in triangle port graphs](notes/eg64-flexible-triangle-paths-in-expanders.en.md) | Written |
| <a id="n361"></a>N361 | [Mixed small theta factors (Chinese)](notes/mixed-small-theta-factors.zh.md) | Main claim in Lean [51](fidelity.en.md#f51) [52](fidelity.en.md#f52) [53](fidelity.en.md#f53) |
| <a id="n362"></a>N362 | [Mixed small theta logarithmic (Chinese)](notes/mixed-small-theta-logarithmic.zh.md) | Written and computational |
| <a id="n431"></a>N431 | [Small theta logarithmic (Chinese)](notes/small-theta-logarithmic.zh.md) | Main claim in Lean [55](fidelity.en.md#f55) [56](fidelity.en.md#f56) |
| <a id="n445"></a>N445 | [Theta 124 factor (Chinese)](notes/theta-124-factor.zh.md) | Main claim in Lean [52](fidelity.en.md#f52) [55](fidelity.en.md#f55) |

[Back to topics](#topics)

<a id="topic-g"></a>

## Girth, local structure and packings

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n011"></a>N011 | [Packing short thetas without a degree bound](notes/cactus-theta-packing.en.md) | Partial Lean [13](fidelity.en.md#f13) |
| <a id="n015"></a>N015 | [A lower bound on the nonbacktracking spectral radius from chain lengths](notes/core-variational.en.md) | Written |
| <a id="n025"></a>N025 | [Prescribing lengths by intersecting shortest cycles in distance-regular graphs](notes/distance-regular-girth-cycles.en.md) | Partial Lean [01](fidelity.en.md#f01) [02](fidelity.en.md#f02) |
| <a id="n026"></a>N026 | [The remaining odd-girth cases for distance-regular graphs](notes/distance-regular-odd-completion.en.md) | Written and computational |
| <a id="n031"></a>N031 | [When an even length is missing, most nonbacktracking paths near the girth remain unique geodesics](notes/dyadic-return-port-rigidity.en.md) | Written |
| <a id="n115"></a>N115 | [Closed chains among short cycles at a fixed power-of-two total length](notes/eg64-dyadic-total-cycle-fusions.en.md) | Written and computational |
| <a id="n138"></a>N138 | [Shortest power cycles and edge-disjoint packings at fixed girth](notes/eg64-fixed-girth-short-power-packing.en.md) | Written |
| <a id="n309"></a>N309 | [Fixed even girth average (Chinese)](notes/fixed-even-girth-average.zh.md) | Written |
| <a id="n310"></a>N310 | [Fixed even girth seeds (Chinese)](notes/fixed-even-girth-seeds.zh.md) | Written |
| <a id="n313"></a>N313 | [Fixed girth adjuster (Chinese)](notes/fixed-girth-adjuster.zh.md) | Written |
| <a id="n314"></a>N314 | [Fixed girth bounded degree (Chinese)](notes/fixed-girth-bounded-degree.zh.md) | Corollary of a Lean theorem [10](fidelity.en.md#f10) |
| <a id="n315"></a>N315 | [Fixed many high vertices (Chinese)](notes/fixed-many-high-vertices.zh.md) | Written |
| <a id="n316"></a>N316 | [Fixed ordinary girth general (Chinese)](notes/fixed-ordinary-girth-general.zh.md) | Main claim in Lean [10](fidelity.en.md#f10) [11](fidelity.en.md#f11) |
| <a id="n317"></a>N317 | [Fixed short theta (Chinese)](notes/fixed-short-theta.zh.md) | Written |
| <a id="n318"></a>N318 | [Fixed theta general (Chinese)](notes/fixed-theta-general.zh.md) | Partial Lean [12](fidelity.en.md#f12) [13](fidelity.en.md#f13) [14](fidelity.en.md#f14) [15](fidelity.en.md#f15) [16](fidelity.en.md#f16) |
| <a id="n334"></a>N334 | [High even girth (Chinese)](notes/high-even-girth.zh.md) | Main claim in Lean [07](fidelity.en.md#f07) [08](fidelity.en.md#f08) |
| <a id="n335"></a>N335 | [High girth core (Chinese)](notes/high-girth-core.zh.md) | Partial Lean  |
| <a id="n336"></a>N336 | [High girth dyadic (Chinese)](notes/high-girth-dyadic.zh.md) | Written |
| <a id="n337"></a>N337 | [High girth residue covers (Chinese)](notes/high-girth-residue-covers.zh.md) | Written |
| <a id="n345"></a>N345 | [Iterated girth (Chinese)](notes/iterated-girth.zh.md) | Written |
| <a id="n347"></a>N347 | [Linear bounded theta packing (Chinese)](notes/linear-bounded-theta-packing.zh.md) | Written |
| <a id="n348"></a>N348 | [Local cycle gcd and two prime covers (Chinese)](notes/local-cycle-gcd-and-two-prime-covers.zh.md) | Written |
| <a id="n349"></a>N349 | [Local degree deficit (Chinese)](notes/local-degree-deficit.zh.md) | Written |
| <a id="n350"></a>N350 | [Local K4 subdivision (Chinese)](notes/local-k4-subdivision.zh.md) | Written |
| <a id="n351"></a>N351 | [Locally simple primitive walks (Chinese)](notes/locally-simple-primitive-walks.zh.md) | Written and computational |
| <a id="n379"></a>N379 | [One unbounded vertex (Chinese)](notes/one-unbounded-vertex.zh.md) | Written |
| <a id="n417"></a>N417 | [Separated high vertices (Chinese)](notes/separated-high-vertices.zh.md) | Written |
| <a id="n420"></a>N420 | [Short adjustable theta (Chinese)](notes/short-adjustable-theta.zh.md) | Written |
| <a id="n422"></a>N422 | [Short cycle vertex transversal (Chinese)](notes/short-cycle-vertex-transversal.zh.md) | Partial Lean [11](fidelity.en.md#f11) |
| <a id="n423"></a>N423 | [Short ears for packed cycles (Chinese)](notes/short-ears-for-packed-cycles.zh.md) | Written |
| <a id="n425"></a>N425 | [Short theta exits (Chinese)](notes/short-theta-exits.zh.md) | Written |
| <a id="n426"></a>N426 | [Shortest even cycle collar (Chinese)](notes/shortest-even-cycle-collar.zh.md) | Written |
| <a id="n427"></a>N427 | [Shortest even cycle links (Chinese)](notes/shortest-even-cycle-links.zh.md) | Written |
| <a id="n428"></a>N428 | [Shortest even cycle parity obstruction (Chinese)](notes/shortest-even-cycle-parity-obstruction.zh.md) | Written |
| <a id="n429"></a>N429 | [Shortest even cycle shortcut metric (Chinese)](notes/shortest-even-cycle-shortcut-metric.zh.md) | Written |
| <a id="n442"></a>N442 | [Theorem4 fiber trace (Chinese)](notes/theorem4-fiber-trace.zh.md) | Partial Lean [07](fidelity.en.md#f07) |
| <a id="n443"></a>N443 | [Theorem4 graph reductions (Chinese)](notes/theorem4-graph-reductions.zh.md) | Partial Lean [07](fidelity.en.md#f07) |
| <a id="n444"></a>N444 | [Theorem4 stationary growth (Chinese)](notes/theorem4-stationary-growth.zh.md) | Partial Lean  |
| <a id="n452"></a>N452 | [Triple log adjuster (Chinese)](notes/triple-log-adjuster.zh.md) | Written |
| <a id="n453"></a>N453 | [Triple log girth (Chinese)](notes/triple-log-girth.zh.md) | Written |
| <a id="n454"></a>N454 | [Triple log linkage (Chinese)](notes/triple-log-linkage.zh.md) | Written |
| <a id="n456"></a>N456 | [Two cycle port obstruction (Chinese)](notes/two-cycle-port-obstruction.zh.md) | Conditions or limitations |

[Back to topics](#topics)

<a id="topic-e"></a>

## Expansion, random walks and exact cycle lengths

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n043"></a>N043 | [Linearly many disjoint bounded sets with sparse boundary in 2-connected counterexamples](notes/eg64-bounded-sparse-shore-packing.en.md) | Written |
| <a id="n118"></a>N118 | [Exact even cycle lengths in 2-connected expanders after vertex deletions](notes/eg64-even-cycle-lengths-in-expanders-with-deletions.en.md) | Written |
| <a id="n123"></a>N123 | [Replacing the maximum degree bound of an expander by a degree moment](notes/eg64-expander-degree-moments.en.md) | Main claim in Lean [59](fidelity.en.md#f59) |
| <a id="n124"></a>N124 | [Adjustable cycle arcs in local limits of expanders](notes/eg64-expander-escape-arcs.en.md) | Partial Lean  |
| <a id="n125"></a>N125 | [Exact even cycle lengths in 2-connected expanders](notes/eg64-expander-exact-cycles.en.md) | Main claim in Lean [57](fidelity.en.md#f57) |
| <a id="n126"></a>N126 | [Exact even cycle lengths from logarithmic to linear order in 2-connected expanders](notes/eg64-expander-linear-exact-even-cycles.en.md) | Written |
| <a id="n127"></a>N127 | [Expansion decaying with set size and exact even cycle lengths](notes/eg64-expander-profile-cycles.en.md) | Main claim in Lean [60](fidelity.en.md#f60) [61](fidelity.en.md#f61) |
| <a id="n128"></a>N128 | [Expanding subgraphs behind sparse cuts](notes/eg64-expander-sparse-islands.en.md) | Written |
| <a id="n129"></a>N129 | [Closing three loop-erased random walks into a cycle of prescribed even length](notes/eg64-expander-walk-closing.en.md) | Partial Lean  |
| <a id="n303"></a>N303 | [Expander reduction (Chinese)](notes/expander-reduction.zh.md) | Written |
| <a id="n304"></a>N304 | [Expander three ports (Chinese)](notes/expander-three-ports.zh.md) | Written |
| <a id="n311"></a>N311 | [Fixed expansion blocks (Chinese)](notes/fixed-expansion-blocks.zh.md) | Corollary of a Lean theorem [63](fidelity.en.md#f63) |
| <a id="n312"></a>N312 | [Fixed gap switches (Chinese)](notes/fixed-gap-switches.zh.md) | Written |
| <a id="n404"></a>N404 | [Polynomial expansion cycles (Chinese)](notes/polynomial-expansion-cycles.zh.md) | Written |
| <a id="n405"></a>N405 | [Prescribed turn packing (Chinese)](notes/prescribed-turn-packing.zh.md) | Written |
| <a id="n409"></a>N409 | [Private terminal trees (Chinese)](notes/private-terminal-trees.zh.md) | Written |
| <a id="n412"></a>N412 | [Residual short linkage (Chinese)](notes/residual-short-linkage.zh.md) | Written |
| <a id="n413"></a>N413 | [Robust expansion lengths (Chinese)](notes/robust-expansion-lengths.zh.md) | Written |
| <a id="n462"></a>N462 | [Two routes without separation (Chinese)](notes/two-routes-without-separation.zh.md) | Written |
| <a id="n464"></a>N464 | [Unbounded degree ports (Chinese)](notes/unbounded-degree-ports.zh.md) | Conditions or limitations |
| <a id="n467"></a>N467 | [Weak expansion cycles (Chinese)](notes/weak-expansion-cycles.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-d"></a>

## Degrees, edge counts and reductions

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n057"></a>N057 | [Exact expected counts of simple cycles by length after expanding vertices into cubic paths](notes/eg64-cubic-path-expansions.en.md) | Written |
| <a id="n108"></a>N108 | [Components of cubic vertices, girth and the number of higher-degree vertices](notes/eg64-degree-three-components-girth.en.md) | Written |
| <a id="n121"></a>N121 | [Many even cycles just above powers of two from adjacent degree-three vertices](notes/eg64-even-cycles-from-paired-degree-three-vertices.en.md) | Written |
| <a id="n132"></a>N132 | [How many cycles of prescribed lengths survive contraction of a cubic expansion?](notes/eg64-faithful-cubic-packing-and-large-degrees.en.md) | Written |
| <a id="n154"></a>N154 | [High vertices and packed triangles (Chinese)](notes/eg64-high-vertices-and-packed-triangles.zh.md) | Written and computational |
| <a id="n155"></a>N155 | [Hub neighbors near cycles (Chinese)](notes/eg64-hub-neighbors-near-cycles.zh.md) | Written |
| <a id="n184"></a>N184 | [Maximum degree from eight step paths (Chinese)](notes/eg64-maximum-degree-from-eight-step-paths.zh.md) | Written |
| <a id="n185"></a>N185 | [Maximum degree from four and eight (Chinese)](notes/eg64-maximum-degree-from-four-and-eight.zh.md) | Written |
| <a id="n186"></a>N186 | [Minimal counterexample edge density (Chinese)](notes/eg64-minimal-counterexample-edge-density.zh.md) | Written |
| <a id="n200"></a>N200 | [Pentagons at the degree bound (Chinese)](notes/eg64-pentagons-at-the-degree-bound.zh.md) | Written |
| <a id="n224"></a>N224 | [Root degree and block costs (Chinese)](notes/eg64-root-degree-and-block-costs.zh.md) | Written |
| <a id="n237"></a>N237 | [Separator spanning tree (Chinese)](notes/eg64-separator-spanning-tree.zh.md) | Written |
| <a id="n240"></a>N240 | [Short dyadic cycle at large average degree (Chinese)](notes/eg64-short-dyadic-cycle-at-large-average-degree.zh.md) | Written |
| <a id="n248"></a>N248 | [Small sets and short power cycles (Chinese)](notes/eg64-small-sets-and-short-power-cycles.zh.md) | Written |
| <a id="n251"></a>N251 | [Splitting a high vertex (Chinese)](notes/eg64-splitting-a-high-vertex.zh.md) | Written |
| <a id="n332"></a>N332 | [High degree incidences and short cycles (Chinese)](notes/high-degree-incidences-and-short-cycles.zh.md) | Written |
| <a id="n338"></a>N338 | [Hub degree short cycles (Chinese)](notes/hub-degree-short-cycles.zh.md) | Written |
| <a id="n434"></a>N434 | [Sparse contraction cycles (Chinese)](notes/sparse-contraction-cycles.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-b"></a>

## Bipartite graphs, projections and parity

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n006"></a>N006 | [Dual boundary parity conditions for bipartite pieces](notes/bipartite-boundary-codes.en.md) | Written |
| <a id="n007"></a>N007 | [The degree deficit forced by a common odd divisor in bipartite pieces](notes/bipartite-divisor-deficit.en.md) | Written |
| <a id="n008"></a>N008 | [A degree bound when a vertex deletion leaves a bipartite graph](notes/bipartite-hub-density.en.md) | Written |
| <a id="n039"></a>N039 | [Avoiding a prescribed port when six degree-two ports split evenly](notes/eg64-balanced-six-port-paths.en.md) | Written and computational |
| <a id="n062"></a>N062 | [Linear degree deficit for uniformly subdivided subgraphs in cubic graphs](notes/eg64-cubic-uniform-subdivision-barrier.en.md) | Written |
| <a id="n140"></a>N140 | [Bipartite shores with four degree-two vertices and the exact obstruction to one projection](notes/eg64-four-defect-projection-rank.en.md) | Written |
| <a id="n286"></a>N286 | [Two monochromatic four degree (Chinese)](notes/eg64-two-monochromatic-four-degree.zh.md) | Written |
| <a id="n298"></a>N298 | [Width four two ports and five bipartite defects (Chinese)](notes/eg64-width-four-two-ports-and-five-bipartite-defects.zh.md) | Written and computational |
| <a id="n340"></a>N340 | [Induced 4k (Chinese)](notes/induced-4k.zh.md) | Written and computational |
| <a id="n342"></a>N342 | [Inverse distance (Chinese)](notes/inverse-distance.zh.md) | Written and computational |
| <a id="n400"></a>N400 | [Pfaffian cubic bipartite (Chinese)](notes/pfaffian-cubic-bipartite.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-a"></a>

## Apex vertices and boundary matrices

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n027"></a>N027 | [Excluding an odd-cycle transversal of degree eleven with one further vertex of degree four](notes/double-hub-eleven.en.md) | Written |
| <a id="n036"></a>N036 | [Degrees of the other two cut vertices when all three components meet every root](notes/eg64-apex-three-shore-factor-parity.en.md) | Written |
| <a id="n301"></a>N301 | [Eight neighbor apex (Chinese)](notes/eight-neighbor-apex.zh.md) | Main claim in Lean [41](fidelity.en.md#f41) [42](fidelity.en.md#f42) |
| <a id="n308"></a>N308 | [Five boundary parity (Chinese)](notes/five-boundary-parity.zh.md) | Partial Lean [42](fidelity.en.md#f42) |
| <a id="n333"></a>N333 | [High degree products (Chinese)](notes/high-degree-products.zh.md) | Written |
| <a id="n377"></a>N377 | [One sided high factorization (Chinese)](notes/one-sided-high-factorization.zh.md) | Written |
| <a id="n378"></a>N378 | [One sided high neighbors (Chinese)](notes/one-sided-high-neighbors.zh.md) | Written |
| <a id="n381"></a>N381 | [Opposite five boundary (Chinese)](notes/opposite-five-boundary.zh.md) | Written |
| <a id="n382"></a>N382 | [Opposite five exclusion (Chinese)](notes/opposite-five-exclusion.zh.md) | Partial Lean [43](fidelity.en.md#f43) |
| <a id="n383"></a>N383 | [Opposite four invertible (Chinese)](notes/opposite-four-invertible.zh.md) | Written and computational |
| <a id="n384"></a>N384 | [Opposite four kernels (Chinese)](notes/opposite-four-kernels.zh.md) | Written |
| <a id="n385"></a>N385 | [Opposite four quadratic (Chinese)](notes/opposite-four-quadratic.zh.md) | Written |
| <a id="n386"></a>N386 | [Opposite four singular (Chinese)](notes/opposite-four-singular.zh.md) | Written |
| <a id="n387"></a>N387 | [Opposite high four five (Chinese)](notes/opposite-high-four-five.zh.md) | Written |
| <a id="n388"></a>N388 | [Opposite high pair (Chinese)](notes/opposite-high-pair.zh.md) | Written |
| <a id="n415"></a>N415 | [Schur label graph (Chinese)](notes/schur-label-graph.zh.md) | Main claim in Lean [42](fidelity.en.md#f42) |
| <a id="n416"></a>N416 | [Schur twelve boundary (Chinese)](notes/schur-twelve-boundary.zh.md) | Partial Lean [42](fidelity.en.md#f42) |

[Back to topics](#topics)

<a id="topic-o"></a>

## Odd cycles, factors and matchings

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n029"></a>N029 | [An exact power of two as the total length of a cycle family at minimum degree three](notes/dyadic-cycle-packings.en.md) | Partial Lean [40](fidelity.en.md#f40) |
| <a id="n034"></a>N034 | [Layer obstructions for low-deficit cycles and matching switches on 6- and 10-cycles](notes/eg64-alternating-cycle-switches.en.md) | Written |
| <a id="n035"></a>N035 | [How many vertices a matching of edges of weight at least one must miss](notes/eg64-alternating-port-matching.en.md) | Written |
| <a id="n040"></a>N040 | [Two obstructions to extracting a single power-of-two cycle from perfect matchings](notes/eg64-bipartite-matching-dyadic-obstructions.en.md) | Conditions or limitations |
| <a id="n111"></a>N111 | [Two arbitrarily distant hexagons need not alternate simultaneously](notes/eg64-distant-hexagon-matching.en.md) | Written |
| <a id="n153"></a>N153 | [High cyclic connectivity odd packing (Chinese)](notes/eg64-high-cyclic-connectivity-odd-packing.zh.md) | Written |
| <a id="n160"></a>N160 | [Large same band polygon factors (Chinese)](notes/eg64-large-same-band-polygon-factors.zh.md) | Written |
| <a id="n181"></a>N181 | [Matching defect cycle packing (Chinese)](notes/eg64-matching-defect-cycle-packing.zh.md) | Written |
| <a id="n182"></a>N182 | [Matching nov29 (Chinese)](notes/eg64-matching-nov29.zh.md) | Written |
| <a id="n183"></a>N183 | [Matching period width (Chinese)](notes/eg64-matching-period-width.zh.md) | Written and computational |
| <a id="n193"></a>N193 | [Odd cycle transversals and perfect matchings (Chinese)](notes/eg64-odd-cycle-transversals-and-perfect-matchings.zh.md) | Written |
| <a id="n212"></a>N212 | [Polygon band edge phases (Chinese)](notes/eg64-polygon-band-edge-phases.zh.md) | Written |
| <a id="n221"></a>N221 | [Recursive triangle contraction (Chinese)](notes/eg64-recursive-triangle-contraction.zh.md) | Written and computational |
| <a id="n235"></a>N235 | [Separated matching extensions (Chinese)](notes/eg64-separated-matching-extensions.zh.md) | Written |
| <a id="n276"></a>N276 | [Triangle factors without a scale ratio (Chinese)](notes/eg64-triangle-factors-without-a-scale-ratio.zh.md) | Written |
| <a id="n277"></a>N277 | [Triangle quotient short cycle packing (Chinese)](notes/eg64-triangle-quotient-short-cycle-packing.zh.md) | Written |
| <a id="n329"></a>N329 | [Hexagon factor periodic (Chinese)](notes/hexagon-factor-periodic.zh.md) | Written |
| <a id="n330"></a>N330 | [Hexagon factor reduction (Chinese)](notes/hexagon-factor-reduction.zh.md) | Written |
| <a id="n339"></a>N339 | [Independent expansion (Chinese)](notes/independent-expansion.zh.md) | Written |
| <a id="n346"></a>N346 | [Leapfrog cycles (Chinese)](notes/leapfrog-cycles.zh.md) | Written |
| <a id="n371"></a>N371 | [Odd cut factor deficiency (Chinese)](notes/odd-cut-factor-deficiency.zh.md) | Written |
| <a id="n372"></a>N372 | [Odd factor circumference (Chinese)](notes/odd-factor-circumference.zh.md) | Written |
| <a id="n410"></a>N410 | [Pruning block separators (Chinese)](notes/pruning-block-separators.zh.md) | Written |
| <a id="n421"></a>N421 | [Short cycle packing (Chinese)](notes/short-cycle-packing.zh.md) | Written and computational |
| <a id="n432"></a>N432 | [Spanning factors odd packing (Chinese)](notes/spanning-factors-odd-packing.zh.md) | Main claim in Lean [44](fidelity.en.md#f44) [45](fidelity.en.md#f45) [46](fidelity.en.md#f46) [47](fidelity.en.md#f47) [48](fidelity.en.md#f48) [49](fidelity.en.md#f49) [50](fidelity.en.md#f50) |
| <a id="n438"></a>N438 | [Structural (Chinese)](notes/structural.zh.md) | Written and computational |
| <a id="n440"></a>N440 | [Surfaces (Chinese)](notes/surfaces.zh.md) | Written and computational |
| <a id="n458"></a>N458 | [Two monochromatic edges (Chinese)](notes/two-monochromatic-edges.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-k"></a>

## Separators, end blocks and small shores

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n010"></a>N010 | [Bounded shores with small edge boundary in 2-connected counterexamples](notes/bounded-shores.en.md) | Written |
| <a id="n055"></a>N055 | [Two marked-edge tests for cubic counterexamples with bridges](notes/eg64-cubic-bridge-two-marked-edge-tests.en.md) | Written |
| <a id="n059"></a>N059 | [A small edge cut or rerouting on one cycle in 2-connected cubic counterexamples](notes/eg64-cubic-short-theta-routing-obstruction.en.md) | Written |
| <a id="n063"></a>N063 | [Three cycle lengths through a cut vertex and a reduction to 2-connectivity](notes/eg64-cut-vertex-leaf-spectra.en.md) | Written and computational |
| <a id="n074"></a>N074 | [Cycles of both parities through two prescribed vertices or edges after vertex deletion in a cubic graph](notes/eg64-cyclic-connectivity-after-vertex-deletion.en.md) | Written |
| <a id="n079"></a>N079 | [Seven- and eight-step terminal paths and the public record in early December](notes/eg64-dec10-external.en.md) | Written and computational |
| <a id="n090"></a>N090 | [Every component after deletion of any two vertices](notes/eg64-dec10-separator-theta-shores.en.md) | Written |
| <a id="n162"></a>N162 | [Leaf block root paths (Chinese)](notes/eg64-leaf-block-root-paths.zh.md) | Written |
| <a id="n163"></a>N163 | [Leaf root edge switches (Chinese)](notes/eg64-leaf-root-edge-switches.zh.md) | Written |
| <a id="n170"></a>N170 | [Long terminal paths in two ended networks (Chinese)](notes/eg64-long-terminal-paths-in-two-ended-networks.zh.md) | Written and computational |
| <a id="n189"></a>N189 | [Nested four cut forest layers (Chinese)](notes/eg64-nested-four-cut-forest-layers.zh.md) | Written and computational |
| <a id="n213"></a>N213 | [Polylogarithmic shallow cliques in adjustable networks (Chinese)](notes/eg64-polylogarithmic-shallow-cliques-in-adjustable-networks.zh.md) | Written |
| <a id="n217"></a>N217 | [Prescribed paths to cubic neighbors of an apex (Chinese)](notes/eg64-prescribed-paths-to-cubic-neighbors-of-an-apex.zh.md) | Written |
| <a id="n228"></a>N228 | [Rooted shores synchronisation (Chinese)](notes/eg64-rooted-shores-synchronisation.zh.md) | Written and computational |
| <a id="n236"></a>N236 | [Separator degrees and three shores (Chinese)](notes/eg64-separator-degrees-and-three-shores.zh.md) | Written |
| <a id="n252"></a>N252 | [Spqr series order (Chinese)](notes/eg64-spqr-series-order.zh.md) | Written |
| <a id="n256"></a>N256 | [Three components at a two cut (Chinese)](notes/eg64-three-components-at-a-two-cut.zh.md) | Written |
| <a id="n257"></a>N257 | [Three connected replacements at a two cut (Chinese)](notes/eg64-three-connected-replacements-at-a-two-cut.zh.md) | Written |
| <a id="n258"></a>N258 | [Three cut dyadic gap (Chinese)](notes/eg64-three-cut-dyadic-gap.zh.md) | Written |
| <a id="n259"></a>N259 | [Three cut odd core nov29 (Chinese)](notes/eg64-three-cut-odd-core-nov29.zh.md) | Written and computational |
| <a id="n260"></a>N260 | [Three cut port matrices (Chinese)](notes/eg64-three-cut-port-matrices.zh.md) | Written and computational |
| <a id="n262"></a>N262 | [Three cut small shore alignment (Chinese)](notes/eg64-three-cut-small-shore-alignment.zh.md) | Written and computational |
| <a id="n263"></a>N263 | [Three defects two odd cycles (Chinese)](notes/eg64-three-defects-two-odd-cycles.zh.md) | Written and computational |
| <a id="n265"></a>N265 | [Three port cap order (Chinese)](notes/eg64-three-port-cap-order.zh.md) | Written and computational |
| <a id="n267"></a>N267 | [Three port small shore doubling (Chinese)](notes/eg64-three-port-small-shore-doubling.zh.md) | Written and computational |
| <a id="n268"></a>N268 | [Three shore cycle space packing (Chinese)](notes/eg64-three-shore-cycle-space-packing.zh.md) | Written and computational |
| <a id="n281"></a>N281 | [Two deleted vertices odd cycle packing (Chinese)](notes/eg64-two-deleted-vertices-odd-cycle-packing.zh.md) | Written and computational |
| <a id="n285"></a>N285 | [Two layers at a leaf block (Chinese)](notes/eg64-two-layers-at-a-leaf-block.zh.md) | Written |
| <a id="n288"></a>N288 | [Two pole leaf blocks (Chinese)](notes/eg64-two-pole-leaf-blocks.zh.md) | Partial Lean [36](fidelity.en.md#f36) |
| <a id="n292"></a>N292 | [Two separator nov29 (Chinese)](notes/eg64-two-separator-nov29.zh.md) | Written |
| <a id="n293"></a>N293 | [Two shore spectrum matching (Chinese)](notes/eg64-two-shore-spectrum-matching.zh.md) | Conditions or limitations |
| <a id="n306"></a>N306 | [Feedback cycle packing (Chinese)](notes/feedback-cycle-packing.zh.md) | Written and computational |
| <a id="n307"></a>N307 | [Feedback in minimal graphs (Chinese)](notes/feedback-in-minimal-graphs.zh.md) | Written |
| <a id="n319"></a>N319 | [Forest adjacency rank (Chinese)](notes/forest-adjacency-rank.zh.md) | Written and computational |
| <a id="n320"></a>N320 | [Forest parity projection (Chinese)](notes/forest-parity-projection.zh.md) | Written |
| <a id="n322"></a>N322 | [Gallai four step reduction (Chinese)](notes/gallai-four-step-reduction.zh.md) | Written |
| <a id="n354"></a>N354 | [Marked three connected leaves (Chinese)](notes/marked-three-connected-leaves.zh.md) | Written |
| <a id="n418"></a>N418 | [Separator dyadic components (Chinese)](notes/separator-dyadic-components.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-p"></a>

## Terminal paths, rerouting and length spectra

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n028"></a>N028 | [Keeping a single simple cycle through pieces visited twice](notes/double-visit-cycle-switches.en.md) | Written |
| <a id="n030"></a>N030 | [Paths of power-of-two length in a global minimum counterexample](notes/dyadic-ears.en.md) | Partial Lean [24](fidelity.en.md#f24) [36](fidelity.en.md#f36) |
| <a id="n032"></a>N032 | [Choosing two paths differing by one or two edges with a prescribed entry](notes/eg64-adjustable-pair-any-number-of-ports.en.md) | Written |
| <a id="n033"></a>N033 | [A positive fraction of adjustable turns forces a logarithmic-length power cycle](notes/eg64-adjustable-turns-logarithmic-power.en.md) | Written |
| <a id="n038"></a>N038 | [A balanced cycle through many marked vertices using a negative cycle](notes/eg64-balanced-cycle-marked-vertices.en.md) | Written |
| <a id="n042"></a>N042 | [Sumsets of bounded port-to-port length spectra](notes/eg64-bounded-port-sumsets.en.md) | Written |
| <a id="n056"></a>N056 | [First returns through a marked edge and bridges of a simple cycle](notes/eg64-cubic-first-return-and-cycle-bridges.en.md) | Written |
| <a id="n080"></a>N080 | [Four ports after root deletion and prescribed first and last edges](notes/eg64-dec10-four-terminal-paths.en.md) | Written |
| <a id="n085"></a>N085 | [Distinct outside neighbors for blocks of six vertices on induced paths](notes/eg64-dec10-paths.en.md) | Written |
| <a id="n137"></a>N137 | [Transitions for exact lengths in five-port gadgets](notes/eg64-five-port-good-transitions.en.md) | Written |
| <a id="n164"></a>N164 | [Lengths of apex cycles sharing a rim arc (Chinese)](notes/eg64-lengths-of-apex-cycles-sharing-a-rim-arc.zh.md) | Written |
| <a id="n171"></a>N171 | [Longest cycle interlacing bridges (Chinese)](notes/eg64-longest-cycle-interlacing-bridges.zh.md) | Written |
| <a id="n191"></a>N191 | [Nonseparating unit theta routing (Chinese)](notes/eg64-nonseparating-unit-theta-routing.zh.md) | Written |
| <a id="n197"></a>N197 | [Parities of paths from an odd subgraph (Chinese)](notes/eg64-parities-of-paths-from-an-odd-subgraph.zh.md) | Written |
| <a id="n198"></a>N198 | [Path lengths at any two vertices (Chinese)](notes/eg64-path-lengths-at-any-two-vertices.zh.md) | Written |
| <a id="n219"></a>N219 | [Rank scale cycle space obstruction (Chinese)](notes/eg64-rank-scale-cycle-space-obstruction.zh.md) | Conditions or limitations |
| <a id="n225"></a>N225 | [Root path congruence and degree deficit (Chinese)](notes/eg64-root-path-congruence-and-degree-deficit.zh.md) | Written and computational |
| <a id="n226"></a>N226 | [Rooted cycle count order (Chinese)](notes/eg64-rooted-cycle-count-order.zh.md) | Written |
| <a id="n227"></a>N227 | [Rooted path spectrum interpolation (Chinese)](notes/eg64-rooted-path-spectrum-interpolation.zh.md) | Written |
| <a id="n229"></a>N229 | [Routing through distinct physical ports (Chinese)](notes/eg64-routing-through-distinct-physical-ports.zh.md) | Written |
| <a id="n242"></a>N242 | [Shortening many two edge paths (Chinese)](notes/eg64-shortening-many-two-edge-paths.zh.md) | Written |
| <a id="n244"></a>N244 | [Signed port cycle weights (Chinese)](notes/eg64-signed-port-cycle-weights.zh.md) | Written |
| <a id="n255"></a>N255 | [Terminal paths after deleting a hub (Chinese)](notes/eg64-terminal-paths-after-deleting-a-hub.zh.md) | Written |
| <a id="n261"></a>N261 | [Three cut rooted parity (Chinese)](notes/eg64-three-cut-rooted-parity.zh.md) | Written |
| <a id="n266"></a>N266 | [Three port parity projection (Chinese)](notes/eg64-three-port-parity-projection.zh.md) | Written |
| <a id="n278"></a>N278 | [Turn spectrum degree (Chinese)](notes/eg64-turn-spectrum-degree.zh.md) | Written |
| <a id="n279"></a>N279 | [Two arc switch spectrum (Chinese)](notes/eg64-two-arc-switch-spectrum.zh.md) | Written |
| <a id="n302"></a>N302 | [Even cycle divisors (Chinese)](notes/even-cycle-divisors.zh.md) | Written |
| <a id="n352"></a>N352 | [Marked edge spectrum obstructions (Chinese)](notes/marked-edge-spectrum-obstructions.zh.md) | Written |
| <a id="n355"></a>N355 | [Matching contraction cycles (Chinese)](notes/matching-contraction-cycles.zh.md) | Written and computational |
| <a id="n363"></a>N363 | [Mixed two poles (Chinese)](notes/mixed-two-poles.zh.md) | Written |
| <a id="n364"></a>N364 | [Near dyadic even returns (Chinese)](notes/near-dyadic-even-returns.zh.md) | Partial Lean [33](fidelity.en.md#f33) [34](fidelity.en.md#f34) |
| <a id="n365"></a>N365 | [Near dyadic switching obstruction (Chinese)](notes/near-dyadic-switching-obstruction.zh.md) | Conditions or limitations |
| <a id="n366"></a>N366 | [Near power odd cycle bridges (Chinese)](notes/near-power-odd-cycle-bridges.zh.md) | Written |
| <a id="n375"></a>N375 | [Odd step return rail (Chinese)](notes/odd-step-return-rail.zh.md) | Written |
| <a id="n399"></a>N399 | [Peripheral cycle ports (Chinese)](notes/peripheral-cycle-ports.zh.md) | Written |
| <a id="n406"></a>N406 | [Prime cycle covers (Chinese)](notes/prime-cycle-covers.zh.md) | Written |
| <a id="n419"></a>N419 | [Serial scale (Chinese)](notes/serial-scale.zh.md) | Conditions or limitations |
| <a id="n433"></a>N433 | [Sparse adjustable edges (Chinese)](notes/sparse-adjustable-edges.zh.md) | Written |
| <a id="n435"></a>N435 | [Sparse cycle adjusters (Chinese)](notes/sparse-cycle-adjusters.zh.md) | Written |
| <a id="n441"></a>N441 | [Terminal deletion spectra (Chinese)](notes/terminal-deletion-spectra.zh.md) | Written |
| <a id="n448"></a>N448 | [Three pole prime covers (Chinese)](notes/three-pole-prime-covers.zh.md) | Written |
| <a id="n465"></a>N465 | [Vertex disjoint dyadic total (Chinese)](notes/vertex-disjoint-dyadic-total.zh.md) | Written |
| <a id="n468"></a>N468 | [Weighted subdivisions (Chinese)](notes/weighted-subdivisions.zh.md) | Written |
| <a id="n469"></a>N469 | [Weighted theta splits (Chinese)](notes/weighted-theta-splits.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-n"></a>

## Two-terminal networks, weighted bases and gluing

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n054"></a>N054 | [Decomposition when the longest terminal path is twice the shortest plus one](notes/eg64-critical-two-terminal-networks.en.md) | Written and computational |
| <a id="n097"></a>N097 | [The two roots of a 2-connected critical network cannot form a cut pair](notes/eg64-dec10-terminal.en.md) | Written |
| <a id="n098"></a>N098 | [How the difference in terminal path lengths constrains short cycles and girth](notes/eg64-dec10-terminal-girth.en.md) | Written |
| <a id="n109"></a>N109 | [Short power cycles with adjustable turns in graphs of high average degree](notes/eg64-dense-graphs-with-turn-intervals.en.md) | Written |
| <a id="n135"></a>N135 | [Finite closures of periodic two-rail strips and their power cycles](notes/eg64-finite-two-rail-cycle-spectrum.en.md) | Written |
| <a id="n142"></a>N142 | [Gaps at the ends of the path spectrum of a critical two-terminal network](notes/eg64-fringes-of-a-critical-two-terminal-network.en.md) | Conditions or limitations |
| <a id="n157"></a>N157 | [K4 subdivision terminal congruences (Chinese)](notes/eg64-k4-subdivision-terminal-congruences.zh.md) | Written |
| <a id="n188"></a>N188 | [Multiplicative gaps in the seven K4 cycles (Chinese)](notes/eg64-multiplicative-gaps-in-the-seven-k4-cycles.zh.md) | Written |
| <a id="n223"></a>N223 | [Rigidity of a cubic vertex replacement (Chinese)](notes/eg64-rigidity-of-a-cubic-vertex-replacement.zh.md) | Conditions or limitations |
| <a id="n243"></a>N243 | [Signed density butterfly (Chinese)](notes/eg64-signed-density-butterfly.zh.md) | Written |
| <a id="n249"></a>N249 | [Small terminal blocks (Chinese)](notes/eg64-small-terminal-blocks.zh.md) | Written |
| <a id="n254"></a>N254 | [Stretching the seven cycles of K4 (Chinese)](notes/eg64-stretching-the-seven-cycles-of-k4.zh.md) | Written |
| <a id="n289"></a>N289 | [Two pole subdivided ring (Chinese)](notes/eg64-two-pole-subdivided-ring.zh.md) | Written |
| <a id="n460"></a>N460 | [Two pole ring cuts (Chinese)](notes/two-pole-ring-cuts.zh.md) | Written and computational |
| <a id="n461"></a>N461 | [Two poles (Chinese)](notes/two-poles.zh.md) | Written and computational |

[Back to topics](#topics)

<a id="topic-u"></a>

## Common hubs, templates and periods

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n013"></a>N013 | [A path criterion for attaching several bivalent ports to one hub](notes/common-hub-ports.en.md) | Written |
| <a id="n113"></a>N113 | [Power-length paths to a hub from two steps in a prescribed branch](notes/eg64-dyadic-hub-paths-from-two-steps-on-a-branch.en.md) | Written |
| <a id="n114"></a>N114 | [Chains of degree-two vertices in the cores of finite templates](notes/eg64-dyadic-hub-paths-in-template-cores.en.md) | Written |
| <a id="n192"></a>N192 | [Numerical limits of hub branch closures (Chinese)](notes/eg64-numerical-limits-of-hub-branch-closures.zh.md) | Conditions or limitations |
| <a id="n202"></a>N202 | [Period sixteen four hanging branches (Chinese)](notes/eg64-period-sixteen-four-hanging-branches.zh.md) | Written and computational |
| <a id="n203"></a>N203 | [Period sixteen two six cycle patterns (Chinese)](notes/eg64-period-sixteen-two-six-cycle-patterns.zh.md) | Conditions or limitations |
| <a id="n215"></a>N215 | [Power cycles over a tree of finite pieces (Chinese)](notes/eg64-power-cycles-over-a-tree-of-finite-pieces.zh.md) | Written |
| <a id="n296"></a>N296 | [Two spoke lengths (Chinese)](notes/eg64-two-spoke-lengths.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-s"></a>

## Planarity, surfaces and genus

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n053"></a>N053 | [Intervals of contractible cycle lengths on closed surfaces and partial triangle expansions](notes/eg64-contractible-cycle-lengths-in-cubic-surface-maps.en.md) | Written |
| <a id="n131"></a>N131 | [4-cycles and 8-cycles in two matched cycles on a surface](notes/eg64-facial-cycle-permutation.en.md) | Written |
| <a id="n166"></a>N166 | [Long cycle packing obstruction (Chinese)](notes/eg64-long-cycle-packing-obstruction.zh.md) | Written and computational |
| <a id="n167"></a>N167 | [Long cycle systems on surfaces (Chinese)](notes/eg64-long-cycle-systems-on-surfaces.zh.md) | Written |
| <a id="n195"></a>N195 | [One crossing (Chinese)](notes/eg64-one-crossing.zh.md) | Written |
| <a id="n208"></a>N208 | [Planar bipartite spanning deficit (Chinese)](notes/eg64-planar-bipartite-spanning-deficit.zh.md) | Written and computational |
| <a id="n209"></a>N209 | [Planar six degree (Chinese)](notes/eg64-planar-six-degree.zh.md) | Written and computational |
| <a id="n210"></a>N210 | [Planar three triangles (Chinese)](notes/eg64-planar-three-triangles.zh.md) | Written and computational |
| <a id="n211"></a>N211 | [Plane cubic cycle interval after deleting an edge pair (Chinese)](notes/eg64-plane-cubic-cycle-interval-after-deleting-an-edge-pair.zh.md) | Written |
| <a id="n218"></a>N218 | [Projective bipartite six deficit (Chinese)](notes/eg64-projective-bipartite-six-deficit.zh.md) | Written and computational |
| <a id="n238"></a>N238 | [Seven hub four ports (Chinese)](notes/eg64-seven-hub-four-ports.zh.md) | Written |
| <a id="n241"></a>N241 | [Short odd cycles on surfaces (Chinese)](notes/eg64-short-odd-cycles-on-surfaces.zh.md) | Written and computational |
| <a id="n245"></a>N245 | [Six hub theorem (Chinese)](notes/eg64-six-hub-theorem.zh.md) | Partial Lean [66](fidelity.en.md#f66) [67](fidelity.en.md#f67) [68](fidelity.en.md#f68) [69](fidelity.en.md#f69) [70](fidelity.en.md#f70) [71](fidelity.en.md#f71) [72](fidelity.en.md#f72) [73](fidelity.en.md#f73) [79](fidelity.en.md#f79) |
| <a id="n246"></a>N246 | [Six ports nov29 (Chinese)](notes/eg64-six-ports-nov29.zh.md) | Written and computational |
| <a id="n247"></a>N247 | [Small balanced six port shores (Chinese)](notes/eg64-small-balanced-six-port-shores.zh.md) | Written and computational |
| <a id="n275"></a>N275 | [Triangle coverage and pentagon quotient (Chinese)](notes/eg64-triangle-coverage-and-pentagon-quotient.zh.md) | Written and computational |
| <a id="n401"></a>N401 | [Planar and heg comparisons (Chinese)](notes/planar-and-heg-comparisons.zh.md) | External comparison |
| <a id="n402"></a>N402 | [Planar cubic completions (Chinese)](notes/planar-cubic-completions.zh.md) | Partial Lean [71](fidelity.en.md#f71) [72](fidelity.en.md#f72) [73](fidelity.en.md#f73) [79](fidelity.en.md#f79) |
| <a id="n424"></a>N424 | [Short face maps (Chinese)](notes/short-face-maps.zh.md) | Written and computational |
| <a id="n439"></a>N439 | [Surface girth (Chinese)](notes/surface-girth.zh.md) | Written and computational |

[Back to topics](#topics)

<a id="topic-w"></a>

## Treewidth, minors and linear orders

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n004"></a>N004 | [A 4- or 8-cycle when one vertex deletion gives an outerplanar graph](notes/apex-outerplane-eight.en.md) | Written |
| <a id="n005"></a>N005 | [A 4- or 8-cycle when deleting one vertex leaves treewidth at most two](notes/apex-partial-two-tree.en.md) | Partial Lean [17](fidelity.en.md#f17) |
| <a id="n239"></a>N239 | [Shallow minors and adjustable turns (Chinese)](notes/eg64-shallow-minors-and-adjustable-turns.zh.md) | Written |
| <a id="n273"></a>N273 | [Tree of cycle ports (Chinese)](notes/eg64-tree-of-cycle-ports.zh.md) | Written |
| <a id="n274"></a>N274 | [Treewidth and paths outside contracted triangles (Chinese)](notes/eg64-treewidth-and-paths-outside-contracted-triangles.zh.md) | Written |
| <a id="n353"></a>N353 | [Marked partial two tree stability (Chinese)](notes/marked-partial-two-tree-stability.zh.md) | Written and computational |
| <a id="n390"></a>N390 | [P free termination (Chinese)](notes/p-free-termination.zh.md) | Written |
| <a id="n391"></a>N391 | [Pathwidth four (Chinese)](notes/pathwidth-four.zh.md) | Written and computational |
| <a id="n450"></a>N450 | [Treewidth degree three apex (Chinese)](notes/treewidth-degree-three-apex.zh.md) | Written and computational |
| <a id="n451"></a>N451 | [Treewidth three (Chinese)](notes/treewidth-three.zh.md) | Written and computational |
| <a id="n457"></a>N457 | [Two deletions pathwidth two (Chinese)](notes/two-deletions-pathwidth-two.zh.md) | Written and computational |
| <a id="n463"></a>N463 | [Two separators modular treewidth (Chinese)](notes/two-separators-modular-treewidth.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-m"></a>

## Two matched cycles and permutations

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n009"></a>N009 | [Power cycles in two tracks with a bounded-offset edge cover](notes/bounded-offset-bipartite-edge-cover.en.md) | Written |
| <a id="n018"></a>N018 | [Two equal cycles joined by an arbitrary perfect matching](notes/cycle-permutation.en.md) | Written and computational |
| <a id="n037"></a>N037 | [Positive density in both directions for partner rails of two matched cycles](notes/eg64-asymmetric-partner-densities.en.md) | Written |
| <a id="n044"></a>N044 | [Gaps in two-rung base-cycle lengths for a purely unrectifiable permuton support](notes/eg64-cantor-permuton-two-rung-gap.en.md) | Written |
| <a id="n064"></a>N064 | [Power cycles when the phase support contains an open set](notes/eg64-cycle-matchings-open-phase-support.en.md) | Written |
| <a id="n065"></a>N065 | [Finitely many arbitrarily moving large frequencies still force power cycles](notes/eg64-cycle-matchings-with-finitely-many-large-frequencies.en.md) | Written |
| <a id="n066"></a>N066 | [A displacement moment in one direction and exact cycle lengths in matching graphs](notes/eg64-cycle-matchings-with-one-displacement-moment.en.md) | Written |
| <a id="n067"></a>N067 | [Square-summable strong frequencies for two tracks and exact lengths on fibers](notes/eg64-cycle-matchings-with-square-summable-peaks.en.md) | Written |
| <a id="n068"></a>N068 | [Summable strong frequencies under a quadratic energy bound force a power cycle](notes/eg64-cycle-matchings-with-summable-frequency-peaks.en.md) | Written |
| <a id="n069"></a>N069 | [Matchings between two cycles from generalized arithmetic progression boxes](notes/eg64-cycle-permutation-progression-boxes.en.md) | Written |
| <a id="n070"></a>N070 | [Large power cycles in nonaffine matchings of two cycles can require linearly many matching edges](notes/eg64-cycle-permutation-rung-obstruction.en.md) | Written and computational |
| <a id="n071"></a>N071 | [Matchings between two cycles covered by finitely many modular lines](notes/eg64-cycle-permutations-covered-by-modular-lines.en.md) | Written |
| <a id="n072"></a>N072 | [Matchings of two cycles whose graphs have small doubling](notes/eg64-cycle-permutations-with-small-doubling.en.md) | Written |
| <a id="n082"></a>N082 | [Two adjacent edges and short power cycles in a two-layer graph](notes/eg64-dec10-local-squares.en.md) | Written |
| <a id="n086"></a>N086 | [Four consecutive commutation points on a 2-factor of a cubic graph](notes/eg64-dec10-projection.en.md) | Written and computational |
| <a id="n112"></a>N112 | [Rerouting by any fixed change in length in a distributed matching of two cycles](notes/eg64-distributed-matching-fixed-switch.en.md) | Written |
| <a id="n116"></a>N116 | [Additive energy of the entire matching between two cycles and permutation patterns of long chords](notes/eg64-energy-of-the-entire-cycle-matching.en.md) | Written |
| <a id="n130"></a>N130 | [Packing 8-cycles when intervals of nearly half the rim map to independent sets](notes/eg64-extremal-half-interval-matchings.en.md) | Written |
| <a id="n133"></a>N133 | [Families of cuts along matched paths and simple power-of-two cycles](notes/eg64-families-of-cuts-along-matched-paths.en.md) | Written |
| <a id="n141"></a>N141 | [Long four-rung cycles in matched cycles of nearly minimum additive energy](notes/eg64-four-rung-cycles-at-low-energy.en.md) | Written |
| <a id="n156"></a>N156 | [Intermediate distances on short cycles (Chinese)](notes/eg64-intermediate-distances-on-short-cycles.zh.md) | Written |
| <a id="n168"></a>N168 | [Long monotone submatchings (Chinese)](notes/eg64-long-monotone-submatchings.zh.md) | Written |
| <a id="n175"></a>N175 | [Low energy subsets of cycle permutation matchings (Chinese)](notes/eg64-low-energy-subsets-of-cycle-permutation-matchings.zh.md) | Written |
| <a id="n176"></a>N176 | [Low multiplicity chord obstruction (Chinese)](notes/eg64-low-multiplicity-chord-obstruction.zh.md) | Written and computational |
| <a id="n177"></a>N177 | [Low run intervals at growing scales (Chinese)](notes/eg64-low-run-intervals-at-growing-scales.zh.md) | Written |
| <a id="n187"></a>N187 | [Mobius two rung lengths (Chinese)](notes/eg64-mobius-two-rung-lengths.zh.md) | Written |
| <a id="n199"></a>N199 | [Pentagons and distributed matching (Chinese)](notes/eg64-pentagons-and-distributed-matching.zh.md) | Written |
| <a id="n206"></a>N206 | [Permutation pattern minors (Chinese)](notes/eg64-permutation-pattern-minors.zh.md) | Written |
| <a id="n207"></a>N207 | [Permuton support and short switches (Chinese)](notes/eg64-permuton-support-and-short-switches.zh.md) | Written |
| <a id="n214"></a>N214 | [Polynomial cycle permutations (Chinese)](notes/eg64-polynomial-cycle-permutations.zh.md) | Written |
| <a id="n220"></a>N220 | [Rational two rung lengths (Chinese)](notes/eg64-rational-two-rung-lengths.zh.md) | Written |
| <a id="n230"></a>N230 | [Run counts and expansion in cycle permutations (Chinese)](notes/eg64-run-counts-and-expansion-in-cycle-permutations.zh.md) | Written |
| <a id="n233"></a>N233 | [Semicircle matching runs (Chinese)](notes/eg64-semicircle-matching-runs.zh.md) | Written |
| <a id="n234"></a>N234 | [Semicircle one run (Chinese)](notes/eg64-semicircle-one-run.zh.md) | Written and computational |
| <a id="n270"></a>N270 | [Tight successor steps (Chinese)](notes/eg64-tight-successor-steps.zh.md) | Written |
| <a id="n272"></a>N272 | [Translations of cycle matching windows (Chinese)](notes/eg64-translations-of-cycle-matching-windows.zh.md) | Written |
| <a id="n290"></a>N290 | [Two rails with unequal cell lengths (Chinese)](notes/eg64-two-rails-with-unequal-cell-lengths.zh.md) | Written |
| <a id="n291"></a>N291 | [Two rung powers from displacement chains (Chinese)](notes/eg64-two-rung-powers-from-displacement-chains.zh.md) | Written |
| <a id="n295"></a>N295 | [Two spans in cycle matchings (Chinese)](notes/eg64-two-spans-in-cycle-matchings.zh.md) | Written and computational |
| <a id="n300"></a>N300 | [Zero density neighbour rails (Chinese)](notes/eg64-zero-density-neighbour-rails.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-h"></a>

## Hamilton cycles and chord spans

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n073"></a>N073 | [Attachment order of tripods outside a cycle and exact power lengths](notes/eg64-cycle-tripod-shapes.en.md) | Written and computational |
| <a id="n092"></a>N092 | [Matching displacements and the density of chords of one span on a 2-factor](notes/eg64-dec10-span-density.en.md) | Written and computational |
| <a id="n093"></a>N093 | [Equality in the two-thirds bound for one span and a strict improvement for long spans](notes/eg64-dec10-span-equality.en.md) | Written and computational |
| <a id="n094"></a>N094 | [Span-five chords on an even cycle and consecutive even cycle lengths](notes/eg64-dec10-span-five.en.md) | Written and computational |
| <a id="n095"></a>N095 | [The exact number of span-five chords needed on an even cycle](notes/eg64-dec10-span-five-exact.en.md) | Written |
| <a id="n096"></a>N096 | [Span-five chords covering half an even cycle force a power cycle](notes/eg64-dec10-span-five-half.en.md) | Written |
| <a id="n110"></a>N110 | [Frequencies of rotation and reflection labels on chords of a cycle](notes/eg64-dihedral-chord-entropy.en.md) | Written |
| <a id="n117"></a>N117 | [The span entropy of chords selected on an even cycle must grow](notes/eg64-even-cycle-chord-span-entropy.en.md) | Written and computational |
| <a id="n119"></a>N119 | [Any fixed number of chord spans misses a positive fraction of a long even cycle](notes/eg64-even-cycle-span-cover.en.md) | Written and computational |
| <a id="n120"></a>N120 | [Tightness of shortest chord spans on even cycles](notes/eg64-even-cycle-tight-numeric-spans.en.md) | Written and computational |
| <a id="n122"></a>N122 | [Crossing macroscopic chords and shortening past half the order while preserving parity](notes/eg64-even-surplus-from-crossing-support.en.md) | Written and computational |
| <a id="n143"></a>N143 | [Savings along geodesics and tail bounds for long chords](notes/eg64-geodesic-savings-and-chord-tails.en.md) | Written |
| <a id="n144"></a>N144 | [Shortening to half the order while retaining several prescribed arcs and bounded-span chords](notes/eg64-hamiltonian-bounded-span-reservoir.en.md) | Written and computational |
| <a id="n145"></a>N145 | [A chord matching on one even cycle covered by sets of small doubling](notes/eg64-hamiltonian-chord-matchings-with-small-doubling.en.md) | Written and computational |
| <a id="n146"></a>N146 | [Chord spans at consecutive vertices of a Hamilton cycle](notes/eg64-hamiltonian-chord-spans.en.md) | Written and computational |
| <a id="n147"></a>N147 | [Local restrictions on finitely many long chord spans of a Hamilton cycle](notes/eg64-hamiltonian-finitely-many-spans.en.md) | Written |
| <a id="n148"></a>N148 | [A bounded number of spans also bounds the second smallest span](notes/eg64-hamiltonian-second-small-span.en.md) | Written |
| <a id="n149"></a>N149 | [Hamiltonian short chord density (Chinese)](notes/eg64-hamiltonian-short-chord-density.zh.md) | Written and computational |
| <a id="n150"></a>N150 | [Hamiltonian three span bound (Chinese)](notes/eg64-hamiltonian-three-span-bound.zh.md) | Written and computational |
| <a id="n151"></a>N151 | [Hamiltonian two chord discrepancy (Chinese)](notes/eg64-hamiltonian-two-chord-discrepancy.zh.md) | Conditions or limitations |
| <a id="n152"></a>N152 | [Hamiltonian two spans (Chinese)](notes/eg64-hamiltonian-two-spans.zh.md) | Written and computational |
| <a id="n172"></a>N172 | [Longest even cycle common ear span (Chinese)](notes/eg64-longest-even-cycle-common-ear-span.zh.md) | Written |
| <a id="n173"></a>N173 | [Longest even cycle external ears (Chinese)](notes/eg64-longest-even-cycle-external-ears.zh.md) | Written |
| <a id="n174"></a>N174 | [Longest even cycle ordered bridges (Chinese)](notes/eg64-longest-even-cycle-ordered-bridges.zh.md) | Written |
| <a id="n194"></a>N194 | [Odd Hamiltonian local strips (Chinese)](notes/eg64-odd-hamiltonian-local-strips.zh.md) | Written |
| <a id="n294"></a>N294 | [Two span chord cover (Chinese)](notes/eg64-two-span-chord-cover.zh.md) | Written and computational |

[Back to topics](#topics)

<a id="topic-y"></a>

## Automorphisms, orbits and transitive graphs

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n041"></a>N041 | [Bipartite graphs transitive on each color class](notes/eg64-bipartition-transitive.en.md) | Written |
| <a id="n081"></a>N081 | [Components formed by largest orbits of a 2-group](notes/eg64-dec10-largest-orbits.en.md) | Written and computational |
| <a id="n089"></a>N089 | [Separator stabilizers and 2-group actions in a minimum counterexample](notes/eg64-dec10-separator-symmetry.en.md) | Written |
| <a id="n099"></a>N099 | [Three vertex orbits under a 2-group action](notes/eg64-dec10-two-group-orbit-cycles.en.md) | Written |
| <a id="n134"></a>N134 | [Cyclic layouts of counterexamples with boundedly many vertex orbits](notes/eg64-few-orbits-cyclic-layout.en.md) | Written |
| <a id="n196"></a>N196 | [One ended periodic axis (Chinese)](notes/eg64-one-ended-periodic-axis.zh.md) | Written |
| <a id="n231"></a>N231 | [Schreier stabilizers (Chinese)](notes/eg64-schreier-stabilizers.zh.md) | Written |
| <a id="n253"></a>N253 | [Stationary two ended graphs (Chinese)](notes/eg64-stationary-two-ended-graphs.zh.md) | Written |
| <a id="n271"></a>N271 | [Transitive finite counterexamples (Chinese)](notes/eg64-transitive-finite-counterexamples.zh.md) | Written |
| <a id="n282"></a>N282 | [Two ended bipart transitive (Chinese)](notes/eg64-two-ended-bipart-transitive.zh.md) | Written |
| <a id="n283"></a>N283 | [Two ended periodic general (Chinese)](notes/eg64-two-ended-periodic-general.zh.md) | Written |
| <a id="n284"></a>N284 | [Two ended transitive (Chinese)](notes/eg64-two-ended-transitive.zh.md) | Written |
| <a id="n287"></a>N287 | [Two orbit end fibers (Chinese)](notes/eg64-two-orbit-end-fibers.zh.md) | Written and computational |
| <a id="n297"></a>N297 | [Two vertex orbits (Chinese)](notes/eg64-two-vertex-orbits.zh.md) | Written and computational |
| <a id="n299"></a>N299 | [Width two cycle spectrum (Chinese)](notes/eg64-width-two-cycle-spectrum.zh.md) | Written and computational |
| <a id="n407"></a>N407 | [Prime power transitive (Chinese)](notes/prime-power-transitive.zh.md) | Written |
| <a id="n449"></a>N449 | [Transitive growth obstruction (Chinese)](notes/transitive-growth-obstruction.zh.md) | Written |
| <a id="n459"></a>N459 | [Two orbit groups (Chinese)](notes/two-orbit-groups.zh.md) | Written |
| <a id="n466"></a>N466 | [Vertex transitive twice prime power (Chinese)](notes/vertex-transitive-twice-prime-power.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-r"></a>

## Marked trees, cacti and thetas

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n075"></a>N075 | [A terminal triangle of a cactus cannot always be replaced by a marked tree branch](notes/eg64-dec10-cactus-terminal-triangle.en.md) | Written |
| <a id="n077"></a>N077 | [Odd terminal blocks in a cactus](notes/eg64-dec10-decorated-odd-terminal-cycles.en.md) | Written and computational |
| <a id="n084"></a>N084 | [Heights of attached trees on a theta with odd arms](notes/eg64-dec10-odd-theta-branches.en.md) | Written and computational |
| <a id="n088"></a>N088 | [Independent verification of the recursive cactus spectra](notes/eg64-dec10-recursive-cactus-audit.en.md) | Written and computational |
| <a id="n091"></a>N091 | [Parity of marks in a theta with a short arm](notes/eg64-dec10-short-theta.en.md) | Written and computational |
| <a id="n100"></a>N100 | [Two kinds of marks on arbitrary cacti](notes/eg64-dec10-two-mark-all-cacti.en.md) | Written and computational |
| <a id="n101"></a>N101 | [Two marks on cacti and the odd factors of cycle lengths](notes/eg64-dec10-two-mark-cactus.en.md) | Written and computational |
| <a id="n102"></a>N102 | [One central cycle and arbitrarily many terminal cycles](notes/eg64-dec10-two-mark-end-cycles.en.md) | Written and computational |
| <a id="n103"></a>N103 | [Thetas with all three arms of length at least four](notes/eg64-dec10-two-mark-theta.en.md) | Written and computational |
| <a id="n104"></a>N104 | [Distances between two kinds of marks on a tree](notes/eg64-dec10-two-mark-tree.en.md) | Written |
| <a id="n105"></a>N105 | [Two kinds of marks on a unicyclic graph](notes/eg64-dec10-two-mark-unicycle.en.md) | Written and computational |
| <a id="n107"></a>N107 | [Forbidden marked paths in two triangles joined by a path](notes/eg64-dec10-two-triangle-ends.en.md) | Written |
| <a id="n178"></a>N178 | [Marked leaves one hub (Chinese)](notes/eg64-marked-leaves-one-hub.zh.md) | Written |
| <a id="n179"></a>N179 | [Matched binary forests (Chinese)](notes/eg64-matched-binary-forests.zh.md) | Written |
| <a id="n180"></a>N180 | [Matched binary trees (Chinese)](notes/eg64-matched-binary-trees.zh.md) | Written |
| <a id="n269"></a>N269 | [Three trees terminal cycles (Chinese)](notes/eg64-three-trees-terminal-cycles.zh.md) | Written |
| <a id="n373"></a>N373 | [Odd girth sibling paths (Chinese)](notes/odd-girth-sibling-paths.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-c"></a>

## Graph covers, groups and monodromy

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n001"></a>N001 | [Cycles of length divisible by four in maximal abelian covers](notes/abelian-covers.en.md) | Written |
| <a id="n002"></a>N002 | [Power-cycle certificates for arbitrary abelian covers](notes/abelian-quotients.en.md) | Written and computational |
| <a id="n012"></a>N012 | [Lifting cycles in Cayley graphs by disjoint two-edge paths](notes/cayley-two-step.en.md) | Written |
| <a id="n045"></a>N045 | [Nilpotent monodromy of class three with distinct matching labels in the abelian quotient](notes/eg64-class-three-distinct-small-abelian.en.md) | Written and computational |
| <a id="n046"></a>N046 | [Power-of-two cycles of length at most 64 for class-three monodromy with a large abelian quotient](notes/eg64-class-three-large-abelian-handcuff.en.md) | Written |
| <a id="n047"></a>N047 | [The Erdős–Gyárfás conjecture for cubic bipartite graphs with monodromy of nilpotency class at most three](notes/eg64-class-three-matching-monodromy.en.md) | Written and computational |
| <a id="n048"></a>N048 | [Repeated abelian labels for monodromy of nilpotency class three](notes/eg64-class-three-repeated-labels.en.md) | Written and computational |
| <a id="n049"></a>N049 | [Small quotients with repeated labels for class-three monodromy](notes/eg64-class-three-small-repeated.en.md) | Written and computational |
| <a id="n050"></a>N050 | [A large abelian quotient gives a 16-cycle for class-two nilpotent monodromy](notes/eg64-class-two-large-abelian-handcuff.en.md) | Written and computational |
| <a id="n051"></a>N051 | [Class-two nilpotent monodromy of three-matching graphs](notes/eg64-class-two-matching-monodromy.en.md) | Written and computational |
| <a id="n078"></a>N078 | [Double covers with edges interchanging the lifts of subdivision midpoints](notes/eg64-dec10-double-cover-midpoints.en.md) | Written |
| <a id="n158"></a>N158 | [Large bicayley (Chinese)](notes/eg64-large-bicayley.zh.md) | Written and computational |
| <a id="n159"></a>N159 | [Large prime matching monodromy (Chinese)](notes/eg64-large-prime-matching-monodromy.zh.md) | Written |
| <a id="n161"></a>N161 | [Leaf block double covers (Chinese)](notes/eg64-leaf-block-double-covers.zh.md) | Written |
| <a id="n165"></a>N165 | [Local stabilizers (Chinese)](notes/eg64-local-stabilizers.zh.md) | Written |
| <a id="n190"></a>N190 | [Nilpotent monodromy decision (Chinese)](notes/eg64-nilpotent-monodromy-decision.zh.md) | Written |
| <a id="n201"></a>N201 | [Period eight single cycle templates (Chinese)](notes/eg64-period-eight-single-cycle-templates.zh.md) | Written |
| <a id="n204"></a>N204 | [Periods in covers of finite pieces (Chinese)](notes/eg64-periods-in-covers-of-finite-pieces.zh.md) | Written |
| <a id="n205"></a>N205 | [Permutation fixed points (Chinese)](notes/eg64-permutation-fixed-points.zh.md) | Written |
| <a id="n216"></a>N216 | [Power of two sheet covers (Chinese)](notes/eg64-power-of-two-sheet-covers.zh.md) | Written |
| <a id="n222"></a>N222 | [Regular cover templates (Chinese)](notes/eg64-regular-cover-templates.zh.md) | Written |
| <a id="n250"></a>N250 | [Solvable prime sheet covers (Chinese)](notes/eg64-solvable-prime-sheet-covers.zh.md) | Written and computational |
| <a id="n264"></a>N264 | [Three double edges (Chinese)](notes/eg64-three-double-edges.zh.md) | Written |
| <a id="n280"></a>N280 | [Two cycle common fixed points (Chinese)](notes/eg64-two-cycle-common-fixed-points.zh.md) | Written |
| <a id="n323"></a>N323 | [Haar class three (Chinese)](notes/haar-class-three.zh.md) | Written and computational |
| <a id="n324"></a>N324 | [Haar commuting conjugate (Chinese)](notes/haar-commuting-conjugate.zh.md) | Written |
| <a id="n343"></a>N343 | [Involutions (Chinese)](notes/involutions.zh.md) | Written |
| <a id="n356"></a>N356 | [Metabelian Haar (Chinese)](notes/metabelian-haar.zh.md) | Written and computational |
| <a id="n357"></a>N357 | [Metabelian split (Chinese)](notes/metabelian-split.zh.md) | Written and computational |
| <a id="n358"></a>N358 | [Metabelian transitive (Chinese)](notes/metabelian-transitive.zh.md) | Written and computational |
| <a id="n367"></a>N367 | [Nilpotent by abelian transitive (Chinese)](notes/nilpotent-by-abelian-transitive.zh.md) | Written and computational |
| <a id="n368"></a>N368 | [Nilpotent Haar (Chinese)](notes/nilpotent-haar.zh.md) | Written and computational |
| <a id="n370"></a>N370 | [Normal p group orbits (Chinese)](notes/normal-p-group-orbits.zh.md) | Written |
| <a id="n376"></a>N376 | [One matching p groups (Chinese)](notes/one-matching-p-groups.zh.md) | Written and computational |
| <a id="n389"></a>N389 | [Orientations (Chinese)](notes/orientations.zh.md) | Written |

[Back to topics](#topics)

<a id="topic-l"></a>

## Diameter, distance layers and equal-depth trees

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n019"></a>N019 | [Cycles on equal-depth leaves and power-of-two cycle lengths](notes/cycles.en.md) | Written and computational |
| <a id="n024"></a>N024 | [Power cycles in graphs of small diameter](notes/diameter-cycles.en.md) | Written and computational |
| <a id="n060"></a>N060 | [Changing the total length of two rails in cubic bipartite strips](notes/eg64-cubic-two-rail-length-changes.en.md) | Written |
| <a id="n061"></a>N061 | [Off-rail components with multiple cycles for shortest rails in cubic bipartite strips](notes/eg64-cubic-two-rails-pseudoforest.en.md) | Written |
| <a id="n076"></a>N076 | [Deleting any prescribed edge in diameter three still leaves a 4- or 8-cycle](notes/eg64-dec10-compact-shore.en.md) | Written and computational |
| <a id="n083"></a>N083 | [Two terminals and a prescribed edge deletion at diameter four](notes/eg64-dec10-native-shore-d4.en.md) | Written and computational |
| <a id="n087"></a>N087 | [Two-terminal networks of radius at most two after adding one edge](notes/eg64-dec10-radius2-shortcut.en.md) | Written and computational |
| <a id="n106"></a>N106 | [Two depth-two trees with an arbitrary 2-factor on their leaves](notes/eg64-dec10-two-trees-leaf-cycles.en.md) | Written and computational |
| <a id="n232"></a>N232 | [Second neighborhood of a shortest odd cycle (Chinese)](notes/eg64-second-neighborhood-of-a-shortest-odd-cycle.zh.md) | Written |
| <a id="n321"></a>N321 | [Foundry circumference (Chinese)](notes/foundry-circumference.zh.md) | Written and computational |

[Back to topics](#topics)

<a id="topic-x"></a>

## Constructions, certificates and external comparisons

| No. | Note | Evidence |
| --- | --- | --- |
| <a id="n014"></a>N014 | [Seven- and fifteen-vertex substitutions on arbitrary bases](notes/constructions.en.md) | Partial Lean [22](fidelity.en.md#f22) [24](fidelity.en.md#f24) |
| <a id="n016"></a>N016 | [Contributions of two public projects to Erdős problem 64](notes/cover-certificates-and-switches.en.md) | External comparison |
| <a id="n305"></a>N305 | [F6 splice (Chinese)](notes/f6-splice.zh.md) | Partial Lean [20](fidelity.en.md#f20) [23](fidelity.en.md#f23) |
| <a id="n380"></a>N380 | [Only16 (Chinese)](notes/only16.zh.md) | Written and computational |
| <a id="n455"></a>N455 | [Tutte optimum (Chinese)](notes/tutte-optimum.zh.md) | Written and computational |

[Back to topics](#topics)
