# Chapters of the research archive

[中文](index.zh.md) · [Archive](../README.md) · [Technical notes](library.en.md) · [Lean scope](lean.en.md) · [Statement comparison](fidelity.en.md) · [Computations](computations.en.md)

**The general conjecture remains unresolved.** These 14 chapters preserve the original theorem and section numbering and contain the main text and proofs. Longer proofs, supplementary results and programs also have separate entries. Each chapter opens with its formalization status. Before citing a Lean result, compare the hypotheses and conclusion of the corresponding declaration.

For an introduction see the [overview](results.en.md) and [structural results](structural-results.en.md). The [detailed proof of Theorem 4](theorem-4.en.md) and [individual axiom dependencies](declarations.en.md) are available separately.

[Supplements to the main text](#supplements) · [Notes by topic](library.en.md#topics)

<a id="contents"></a>

## Main text

| Numbers | Chapter | Sections |
| --- | --- | --- |
| §§1–3 | [Shortest cycles, pentagons and hexagons](chapters/short-cycles.en.md) | [Contents](#c01) |
| §4 | [Even girth, fixed girth and treewidth](chapters/girth.en.md) | [Contents](#c02) |
| §5 | [Upper bounds from finite constructions](chapters/constructions.en.md) | [Contents](#c03) |
| §§6.1–6.8 | [Prescribed ears, lengths and bipartite reduction](chapters/reductions.en.md) | [Contents](#c04) |
| §§6.9–6.13 | [Odd cycles, separators and total length](chapters/separators.en.md) | [Contents](#c05) |
| §§6.14–6.18 | [Transversal degree, spanning factors and small thetas](chapters/factors.en.md) | [Contents](#c06) |
| §§6.19–6.21 | [Exact even lengths, a planar hub and the cycle space](chapters/expansion.en.md) | [Contents](#c07) |
| §§6.22–6.30 | [Symmetry, monodromy and small cuts](chapters/symmetry.en.md) | [Contents](#c08) |
| §§6.31–6.42 | [Order in matchings, chord spans and width](chapters/matchings.en.md) | [Contents](#c09) |
| §§6.43–6.54 | [Terminal paths, switches and packings](chapters/ports.en.md) | [Contents](#c10) |
| §§6.55–6.66 | [Size, surfaces and deletion in expanders](chapters/sparsity.en.md) | [Contents](#c11) |
| §§6.67–6.78 | [Degree bounds, hubs and 2-factors](chapters/degrees.en.md) | [Contents](#c12) |
| §§6.79–6.88 | [Adjustable cycles and two-terminal networks](chapters/networks.en.md) | [Contents](#c13) |
| §§6.89–6.94 | [Matching chords, marks and diameter four](chapters/latest.en.md) | [Contents](#c14) |

<a id="c01"></a>

### [§§1–3 · Shortest cycles, pentagons and hexagons](chapters/short-cycles.en.md)

> Partial formalization. Lean covers path, length and finite classification lemmas. All three global conclusions also use written proofs.

- [1. Prescribing lengths by intersecting shortest cycles](chapters/short-cycles.en.md#sec-1)
- [2. Pentagon covers](chapters/short-cycles.en.md#sec-2)
- [3. Hexagon covers and gluing along edges](chapters/short-cycles.en.md#sec-3)

[Back to chapters](#contents)

<a id="c02"></a>

### [§4 · Even girth, fixed girth and treewidth](chapters/girth.en.md)

> Lean proves Theorem 4 and the main fixed ordinary-girth and linear packing results of §4.5. Prescribed lengths and §§4.6–4.8 have partial coverage.

- [4.1. Separating triangles at vertices of arbitrary degree](chapters/girth.en.md#sec-4-1)
- [4.2. Exact lengths on base edges](chapters/girth.en.md#sec-4-2)
- [4.3. A strict spectral margin in three cases](chapters/girth.en.md#sec-4-3)
- [4.4. Preserving simplicity under projection](chapters/girth.en.md#sec-4-4)
- [4.5. A fixed ordinary-girth threshold](chapters/girth.en.md#sec-4-5)
- [4.6. Linear packings of short even cycles and small thetas without a degree cap](chapters/girth.en.md#sec-4-6)
- [4.7. Two exits from short cycles and bounded-degree subdivisions of $K_4$](chapters/girth.en.md#sec-4-7)
- [4.8. One deletion, 4- and 8-cycles, and transversals of $K_4$ subdivisions](chapters/girth.en.md#sec-4-8)

[Back to chapters](#contents)

<a id="c03"></a>

### [§5 · Upper bounds from finite constructions](chapters/constructions.en.md)

> Partial formalization. Lean checks cubicity and a 64-cycle at order 370. The length exclusions and restricted optimality rely on programs and written arguments.

- [Checking the constructions of orders 370, 9,076 and 8,862](computations.en.md)

[Back to chapters](#contents)

<a id="c04"></a>

### [§§6.1–6.8 · Prescribed ears, lengths and bipartite reduction](chapters/reductions.en.md)

> The main results of §§6.1–6.7 are written. Lean proves the bipartite reduction with three low degrees, strict independent set expansion and survival of an odd cycle after deleting an edge in §6.8.

- [6.1. Power-length external ears on triangles and pentagons](chapters/reductions.en.md#sec-6-1)
- [6.2. Visiting many adjustable pieces on one simple cycle](chapters/reductions.en.md#sec-6-2)
- [6.3. Keeping the same two ports](chapters/reductions.en.md#sec-6-3)
- [6.4. Simultaneous contractions of short cycles](chapters/reductions.en.md#sec-6-4)
- [6.5. Keeping near-power witnesses at the same scale](chapters/reductions.en.md#sec-6-5)
- [6.6. Two power targets from one external ear](chapters/reductions.en.md#sec-6-6)
- [6.7. Three vertices outside all-cubic triangles](chapters/reductions.en.md#sec-6-7)
- [6.8. Three low-degree vertices in a bipartite subgraph](chapters/reductions.en.md#sec-6-8)

[Back to chapters](#contents)

<a id="c05"></a>

### [§§6.9–6.13 · Odd cycles, separators and total length](chapters/separators.en.md)

> Lean proves selected deletion, path and shore statements, and the total length theorem of §6.13. The odd-cycle dichotomy and some decomposition steps still require written arguments.

- [6.9. Disjoint odd cycles or a unique common vertex](chapters/separators.en.md#sec-6-9)
- [6.10. Two near-power path lengths for the same pair of ends](chapters/separators.en.md#sec-6-10)
- [6.11. Odd lengths on the two sides of a small cut](chapters/separators.en.md#sec-6-11)
- [6.12. Largest piece in a cyclic decomposition by 2-edge cuts](chapters/separators.en.md#sec-6-12)
- [6.13. Prescribing the total length of disjoint simple cycles](chapters/separators.en.md#sec-6-13)

[Back to chapters](#contents)

<a id="c06"></a>

### [§§6.14–6.18 · Transversal degree, spanning factors and small thetas](chapters/factors.en.md)

> Lean proves specified transversal degree bounds, support at degree twelve, 2-factor deficit results and the main small-theta gluing theorem. Stronger classifications and mixed-type length bounds are separate.

- [6.14. Excluding a degree-eight boundary at a common vertex of odd cycles](chapters/factors.en.md#sec-6-14)
- [6.15. Excluding degree ten and the residual degree-twelve case](chapters/factors.en.md#sec-6-15)
- [6.16. High-degree vertices on the two sides of an odd-cycle transversal](chapters/factors.en.md#sec-6-16)
- [6.17. Spanning 2-factors and disjoint odd cycles in minimum counterexamples](chapters/factors.en.md#sec-6-17)
- [6.18. Small theta pieces and the length of one cycle](chapters/factors.en.md#sec-6-18)

[Back to chapters](#contents)

<a id="c07"></a>

### [§§6.19–6.21 · Exact even lengths, a planar hub and the cycle space](chapters/expansion.en.md)

> Lean proves four exact even-length intervals in §6.19. The critical four-dimensional case and §6.20 are partial. The new conclusions in §6.21 have no end-to-end formalization.

- [6.19. Exact even lengths from logarithmic to square-root scale in expanders](chapters/expansion.en.md#sec-6-19)
- [6.20. A unique degree-six vertex in a planar graph](chapters/expansion.en.md#sec-6-20)
- [6.21. Cycle-space totals versus one simple cycle](chapters/expansion.en.md#sec-6-21)

[Back to chapters](#contents)

<a id="c08"></a>

### [§§6.22–6.30 · Symmetry, monodromy and small cuts](chapters/symmetry.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.22. Sufficiently large vertex-transitive or edge-transitive graphs](chapters/symmetry.en.md#sec-6-22)
- [6.23. Boundedly many orbits, four-vertex cuts and bi-Cayley graphs](chapters/symmetry.en.md#sec-6-23)
- [6.24. Nilpotent matching monodromy of class two or three](chapters/symmetry.en.md#sec-6-24)
- [6.25. Permutation groups and matchings of general counterexamples](chapters/symmetry.en.md#sec-6-25)
- [6.26. At most two vertex orbits](chapters/symmetry.en.md#sec-6-26)
- [6.27. From a cut vertex to a 2-connected counterexample](chapters/symmetry.en.md#sec-6-27)
- [6.28. Number of cycle lengths through a prescribed edge](chapters/symmetry.en.md#sec-6-28)
- [6.29. Two specified edges in a 3-edge cut](chapters/symmetry.en.md#sec-6-29)
- [6.30. Repeated triangle contractions and intersecting 4-cycles](chapters/symmetry.en.md#sec-6-30)

[Back to chapters](#contents)

<a id="c09"></a>

### [§§6.31–6.42 · Order in matchings, chord spans and width](chapters/matchings.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.31. Matchings of pieces and lengths on one base cycle](chapters/matchings.en.md#sec-6-31)
- [6.32. Number of bridges of a longest cycle](chapters/matchings.en.md#sec-6-32)
- [6.33. Cycles forced by every matching inside bounded sets](chapters/matchings.en.md#sec-6-33)
- [6.34. Chord spans on a Hamilton cycle](chapters/matchings.en.md#sec-6-34)
- [6.35. Simultaneous extension of matchings on hexagons](chapters/matchings.en.md#sec-6-35)
- [6.36. Two chord spans on any simple cycle](chapters/matchings.en.md#sec-6-36)
- [6.37. Chord span distributions on even cycles](chapters/matchings.en.md#sec-6-37)
- [6.38. External ears of a longest even cycle](chapters/matchings.en.md#sec-6-38)
- [6.39. How a matching changes cyclic order](chapters/matchings.en.md#sec-6-39)
- [6.40. Systems of long cycles, surface genus and matching order](chapters/matchings.en.md#sec-6-40)
- [6.41. Distributed matchings and independent switches on one base cycle](chapters/matchings.en.md#sec-6-41)
- [6.42. Bipartite graphs of treewidth four allowing low-degree vertices](chapters/matchings.en.md#sec-6-42)

[Back to chapters](#contents)

<a id="c10"></a>

### [§§6.43–6.54 · Terminal paths, switches and packings](chapters/ports.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.43. Divisors of path length differences, bridges and a prescribed total length](chapters/ports.en.md#sec-6-43)
- [6.44. Switches at a prescribed entrance, quotient cycle packings and nested cuts](chapters/ports.en.md#sec-6-44)
- [6.45. Three-port reductions, equal-depth trees and triangle expansions](chapters/ports.en.md#sec-6-45)
- [6.46. Cycle lengths after deleting two adjacent vertices of a plane base](chapters/ports.en.md#sec-6-46)
- [6.47. Four rungs in a cycle permutation graph and low degrees at treewidth four](chapters/ports.en.md#sec-6-47)
- [6.48. Sumsets for two matched cycles and matching chords on a single even cycle](chapters/ports.en.md#sec-6-48)
- [6.49. Odd cycles in cubic counterexamples and switches on a common cycle](chapters/ports.en.md#sec-6-49)
- [6.50. Vertices incident only with long chords on an even cycle](chapters/ports.en.md#sec-6-50)
- [6.51. Simultaneous shortenings of a Hamilton cycle](chapters/ports.en.md#sec-6-51)
- [6.52. A positive fraction of matching edges in the same order](chapters/ports.en.md#sec-6-52)
- [6.53. Packing one power length and shortening paths with prescribed endpoints](chapters/ports.en.md#sec-6-53)
- [6.54. Diameter, nested cuts and two-ended limits in cyclically 5-edge-connected graphs](chapters/ports.en.md#sec-6-54)

[Back to chapters](#contents)

<a id="c11"></a>

### [§§6.55–6.66 · Size, surfaces and deletion in expanders](chapters/sparsity.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.55. Edges in a minimum counterexample](chapters/sparsity.en.md#sec-6-55)
- [6.56. Cycles through the root of an end block and chords of a Hamilton cycle](chapters/sparsity.en.md#sec-6-56)
- [6.57. Identifying scarce high vertices and odd cycles across 3-edge cuts](chapters/sparsity.en.md#sec-6-57)
- [6.58. Edge bipartization, genus and cycles of lengths four, eight and sixteen](chapters/sparsity.en.md#sec-6-58)
- [6.59. Hexagonal faces, 8-cycles and cyclic 4-edge cuts](chapters/sparsity.en.md#sec-6-59)
- [6.60. Large Fourier coefficients for two matched cycles and one Hamilton cycle](chapters/sparsity.en.md#sec-6-60)
- [6.61. Projective planar spanning subgraphs and 5-edge cuts](chapters/sparsity.en.md#sec-6-61)
- [6.62. A linear edge deficit and uniform subdivisions](chapters/sparsity.en.md#sec-6-62)
- [6.63. Exact even lengths in 2-connected expanders after deletions](chapters/sparsity.en.md#sec-6-63)
- [6.64. Half-track run counts and partitions into 8-cycles](chapters/sparsity.en.md#sec-6-64)
- [6.65. Positive-density windows and two dominant spans](chapters/sparsity.en.md#sec-6-65)
- [6.66. Cubic expansions of closed trails and odd-cycle packings](chapters/sparsity.en.md#sec-6-66)

[Back to chapters](#contents)

<a id="c12"></a>

### [§§6.67–6.78 · Degree bounds, hubs and 2-factors](chapters/degrees.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.67. Maximum degree and triangles without 4- and 8-cycles](chapters/degrees.en.md#sec-6-67)
- [6.68. Degree sums on small vertex sets and power cycle length](chapters/degrees.en.md#sec-6-68)
- [6.69. Maximum degree excluding just lengths four, eight and sixteen](chapters/degrees.en.md#sec-6-69)
- [6.70. Two-terminal path lengths after hub deletion](chapters/degrees.en.md#sec-6-70)
- [6.71. Degree sums under the 16-cycle constraint](chapters/degrees.en.md#sec-6-71)
- [6.72. A common hub and covers of finite pieces](chapters/degrees.en.md#sec-6-72)
- [6.73. Closing adjacent branches at period sixteen](chapters/degrees.en.md#sec-6-73)
- [6.74. Three components at a separating pair and odd cycles at larger separators](chapters/degrees.en.md#sec-6-74)
- [6.75. Several paths of power length with common ends and arithmetic at large periods](chapters/degrees.en.md#sec-6-75)
- [6.76. Prescribed paths away from a vertex meeting every odd cycle](chapters/degrees.en.md#sec-6-76)
- [6.77. Shortening many prescribed two-edge paths at once](chapters/degrees.en.md#sec-6-77)
- [6.78. Length variation with a shared arc and 2-factors at a 3-cut](chapters/degrees.en.md#sec-6-78)

[Back to chapters](#contents)

<a id="c13"></a>

### [§§6.79–6.88 · Adjustable cycles and two-terminal networks](chapters/networks.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.79. Seven adjustable base cycles built from two-terminal pieces](chapters/networks.en.md#sec-6-79)
- [6.80. Path lengths between arbitrary vertices and both parities across two shores](chapters/networks.en.md#sec-6-80)
- [6.81. Simple even cycles near power lengths in a minimum counterexample](chapters/networks.en.md#sec-6-81)
- [6.82. A twelve-edge path and stretching the seven cycles](chapters/networks.en.md#sec-6-82)
- [6.83. Edges between original singletons after triangle contractions](chapters/networks.en.md#sec-6-83)
- [6.84. Shallow minors and separators for adjustable pieces](chapters/networks.en.md#sec-6-84)
- [6.85. Large treewidth forces paths of original singletons](chapters/networks.en.md#sec-6-85)
- [6.86. Decomposition and path spectra of critical two-terminal networks](chapters/networks.en.md#sec-6-86)
- [6.87. Cycles of length four or eight after an edge deletion at small diameter](chapters/networks.en.md#sec-6-87)
- [6.88. Critical parallel networks and prescribed first and last edges](chapters/networks.en.md#sec-6-88)

[Back to chapters](#contents)

<a id="c14"></a>

### [§§6.89–6.94 · Matching chords, marks and diameter four](chapters/latest.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

- [6.89. A 2-factor in a cubic graph and chords of a single span](chapters/latest.en.md#sec-6-89)
- [6.90. Distinct outside neighbors on induced paths](chapters/latest.en.md#sec-6-90)
- [6.91. Terminal path length differences and large girth](chapters/latest.en.md#sec-6-91)
- [6.92. Cubic vertex components and girth in a minimum counterexample](chapters/latest.en.md#sec-6-92)
- [6.93. Two marked distances in trees and largest orbits of 2-groups](chapters/latest.en.md#sec-6-93)
- [6.94. Deleting an edge in a two-terminal graph of diameter four](chapters/latest.en.md#sec-6-94)

[Back to chapters](#contents)

<a id="supplements"></a>

## Supplements to the main text

These results supplement or refine the main text. None has an end-to-end Lean proof in this repository. The entries distinguish results using computations.

### Two marks and largest orbits

- [Marked trees](notes/eg64-dec10-two-mark-tree.en.md) gives the distance restrictions on trees. [Marked cacti](notes/eg64-dec10-two-mark-all-cacti.en.md) uses finite tables for arbitrarily many cycles. In a connected cactus on at least two vertices, mark every leaf with both $F,D$ and every degree-two vertex with at least one. There is a power cycle, a simple path of length $2^j-1$ ($j\ge1$) between distinct $F$ vertices, or one of length $2^j-2$ ($j\ge2$) between distinct $D$ vertices. See the [recursive table checks](notes/eg64-dec10-recursive-cactus-audit.en.md) and a [terminal triangle obstructing tree replacement](notes/eg64-dec10-cactus-terminal-triangle.en.md).
- [Largest orbits](notes/eg64-dec10-largest-orbits.en.md) applies the result to a 2-group action. Every component of largest orbits contains a theta. A separate finite enumeration gives at least 16 vertices per component. The general marked graph version already includes the original conjecture. The notes on [long arms](notes/eg64-dec10-two-mark-theta.en.md), [short arms](notes/eg64-dec10-short-theta.en.md) and [trees on odd arms](notes/eg64-dec10-odd-theta-branches.en.md) give partial exclusions and necessary conditions. The [compressed check](computations.en.md) verifies only the encoded length classes and depth restrictions.
- [Double covers with edges between midpoint lifts](notes/eg64-dec10-double-cover-midpoints.en.md) gives a separate written criterion. Start with a loopless multigraph of minimum degree at least three. Subdivide every edge once except at most two, with at most one unsubdivided edge per pair of endpoints. In any double cover, adding an edge between the two lifts of each new midpoint forces a power cycle. The note also bounds edges reversed by a fixed-point-free involution of a cubic graph without power cycles.

### Vertex deletion, prescribed edges and terminal paths

- [Deleting any two vertices](notes/eg64-dec10-separator-theta-shores.en.md) has a written argument. In a graph of minimum degree at least three with no 4- or 8-cycle, every component after deleting any two vertices contains a theta. Minimality of a counterexample is unnecessary.
- [Diameter three](notes/eg64-dec10-compact-shore.en.md) and [diameter four](notes/eg64-dec10-native-shore-d4.en.md) have computer-assisted proofs. Distances are measured with a terminal edge added, but witness cycles use only actual edges. The former gives 4 or 8, the latter 4, 8 or 16. Both give corollaries for each component after any prescribed edge deletion.
- [Computational exclusions for terminal lengths](notes/eg64-dec10-external.en.md) need no diameter bound. If $H+st$ is 2-connected, both $s,t$ have degree at least two, all other degrees are at least three and $H$ has no 4-, 8- or 16-cycle, there is a simple terminal path in $H$ of at least sixteen steps. Thus in a 2-connected graph of minimum degree at least three under the same cycle exclusions every edge lies on a cycle of at least seventeen steps. [Excluding critical parallel blocks](notes/eg64-dec10-terminal.en.md) and [prescribing the first and last edges](notes/eg64-dec10-four-terminal-paths.en.md) need additional order hypotheses relative to a minimum counterexample.

### Different hypotheses on matchings between two cycles

- [Bounded alignment gaps](notes/eg64-cycle-permutation-rung-obstruction.en.md) give a logarithmic upper bound on the shortest power-cycle length. Gap two already admits examples with a lower bound of the same order. The note also separates finite enumerations for two open paths and for track length 28.
- [Finitely many modular lines](notes/eg64-cycle-permutations-covered-by-modular-lines.en.md) and [small doubling sets](notes/eg64-cycle-permutations-with-small-doubling.en.md) give linearly many disjoint cycles of a common bounded power length under the stated high coverage conditions. [Displacement moments](notes/eg64-cycle-matchings-with-one-displacement-moment.en.md) and [phase supports](notes/eg64-cycle-matchings-open-phase-support.en.md) give further sufficient conditions and restrictions on power-cycle-free sequences. None of these hypotheses covers all matchings.

[Back to chapters](#contents) · [All proofs by topic](library.en.md)
