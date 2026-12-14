# Comparing the written claims with the Lean statements

[中文](fidelity.zh.md) · [Chapters](index.en.md) · [Scope](lean.en.md) · [Axioms](declarations.en.md) · [Type check](../lean/checks/Statements.lean)

**This comparison covers 79 selected declarations and their corresponding written claims.** Follow the declaration name for the source. Expand the type below it for the Lean 4.24.0 output of `#check @name`. The pretty-printer can elide inferred types, proof terms and local notation. Consult the linked source for all binders, definitions and context. See the [axiom table](declarations.en.md) for native evaluation and other dependencies.

“Direct statement” applies only to the conclusion described in that entry. “Finite check” concerns a program result or finite objects, with native evaluation recorded separately. “Intermediate step” identifies inputs or implications still needed. A chapter may contain all three. This compares propositions. It does not certify every line of the written proofs or every subsequent corollary.

In the shared definitions, a [power cycle](../lean/Erdos64/Stage.lean#L12) is a simple cycle of length exactly $2^k$ for $k\ge2$, allowing chords. A [global minimum-order counterexample](../lean/Erdos64/BipartiteCore.lean#L235) is nonempty, has minimum degree at least three and has no power cycle, while every smaller nonempty graph of that minimum degree has a power cycle. There is no secondary edge minimization.

[§1](#s1) · [§2](#s2) · [§3](#s3) · [§4](#s4) · [§4.5](#s4-5) · [§4.6](#s4-6) · [§4.8](#s4-8) · [§5](#s5) · [§6.8](#s6-8) · [§6.9](#s6-9) · [§6.10](#s6-10) · [§6.11](#s6-11) · [§6.12](#s6-12) · [§6.13](#s6-13) · [§6.14](#s6-14) · [§6.15](#s6-15) · [§6.16](#s6-16) · [§6.17](#s6-17) · [§6.18](#s6-18) · [§6.19](#s6-19) · [§6.20](#s6-20)

<a id="s1"></a>

## §1 · [Chapter](chapters/short-cycles.en.md)

<a id="f01"></a>

**01 · Intermediate step**  [`hasPowerCycle_of_even_cycle_interval`](../lean/Erdos64/Stage.lean#L108)

The chapter starts from half-girth path coverage. This implication takes a cyclic graph and realization of every even length in $[g,2g-2]$, and concludes a power cycle. Deriving the interval from coverage and handling odd girth still require other arguments.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.hasPowerCycle_of_even_cycle_interval : ∀ {V : Type u_1} {G : SimpleGraph V},
  ¬G.IsAcyclic →
    (∀ (n : ℕ), G.girth ≤ n → n ≤ 2 * G.girth - 2 → Even n → Erdos64.HasCycleLength G n) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f02"></a>

**02 · Intermediate step**  [`hasCycleLength_append_complements`](../lean/Erdos64/Stage.lean#L137)

Given two oppositely directed paths of length $g-t$ between the same ends, with positive length and disjoint edge and tail lists, one gets a simple cycle of length $2g-2t$. Producing such arcs from the intersection of two shortest cycles is a separate step.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.hasCycleLength_append_complements : ∀ {V : Type u_1} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
  {q : G.Walk v u} {g t : ℕ},
  p.length + t = g →
    q.length + t = g →
      0 < p.length →
        p.IsPath →
          q.IsPath →
            p.edges.Disjoint q.edges → p.support.tail.Disjoint q.support.tail → Erdos64.HasCycleLength G (2 * g - 2 * t)
~~~

</details>

<a id="s2"></a>

## §2 · [Chapter](chapters/short-cycles.en.md)

<a id="f03"></a>

**03 · Finite check**  [`short_returns`](../lean/Erdos64/PentagonReturns.lean#L49)

In the disjoint-pentagon case of Theorem 2 the encoded short returns leave no survivor in two phases and only $((3,1),(3,1))$ in the third. Reduction to those inputs and the last 8-cycle detour use written arguments.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.PentagonReturns.short_returns : Erdos64.PentagonReturns.survivors 0 = [] ∧
  Erdos64.PentagonReturns.survivors 1 = [] ∧ Erdos64.PentagonReturns.survivors 2 = [((3, 1), 3, 1)]
~~~

</details>

<a id="f04"></a>

**04 · Finite check**  [`no_joint_short_failure`](../lean/Erdos64/PentagonClusters.lean#L154)

For intersecting pentagons, the three closures cannot all fail on encoded block words of length 2 through 6 and four initial phases. The Boolean equality does not classify the blocks or treat long returns and exceptional uncovered vertices.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.PentagonClusters.no_joint_short_failure : ((List.range 5).all fun n =>
    (Erdos64.PentagonClusters.words✝ (n + 2)).all fun bs =>
      (List.range 4).all fun phase =>
        !Erdos64.PentagonClusters.hasJointFailure✝ (Erdos64.PentagonClusters.rows✝ phase bs)) =
  Bool.true
~~~

</details>

<a id="s3"></a>

## §3 · [Chapter](chapters/short-cycles.en.md)

<a id="f05"></a>

**05 · Finite check**  [`triangle_search`](../lean/Erdos64/TriangleHexagons.lean#L76)

This is the triangle branch of Theorem 3.2. The [search obligations](../lean/Erdos64/TriangleHexagons.lean#L49) seek two hexagons at nearby edges. Starting from one triangle with budget 256, the queue empties after 50 states. Theorem 3.6 assumes only single coverage and uses a different [rooted-triangle classification](notes/rooted-triangle-hexagon-cores.zh.md) and [global proof](notes/cubic-hexagon-edge-cover.en.md).

<details><summary>Show Lean type</summary>

~~~text
Erdos64.TriangleHexagons.triangle_search : Erdos64.TriangleHexagons.explore✝ 256 [#[[1, 2], [0, 2], [0, 1]]] [] =
  Option.some 50
~~~

</details>

<a id="f06"></a>

**06 · Finite check**  [`configuration_counts`](../lean/Erdos64/MixedGluing.lean#L107)

For Theorem 3.4 this declaration counts 10,912 short balanced inputs and 128 four-block inputs. [Route existence](../lean/Erdos64/MixedGluing.lean#L91) is a separate result on balanced words of length 3 to 7 and the four-block double-chord case. Realizing these choices as simple cycles in the host, handling long cycles and obtaining the balanced cycle are additional steps.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.MixedGluing.configuration_counts : have count := fun n =>
  (List.flatMap (fun w => List.filter (Erdos64.MixedGluing.balanced w) (List.range (2 ^ n)))
      (Erdos64.MixedGluing.words n)).length;
(List.map (fun n => count (n + 3)) (List.range 5)).sum = 10912 ∧ count 4 = 128
~~~

</details>

<a id="s4"></a>

## §4 · [Chapter](chapters/girth.en.md)

<a id="f07"></a>

**07 · Direct statement**  [`theorem_four`](../lean/Erdos64/TheoremFour.lean#L10)

The [definitions](../lean/Erdos64/HighEvenGirth.lean#L16) give $n\ge2^{2^{400}}$, minimum degree at least three and exclusion of simple cycles of every even length $t\le10^6\log_2\log_2 n$. Short odd cycles are allowed and the input has no regularity or maximum degree condition. The cycle is in the original graph.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.HighEvenGirth.theorem_four : Erdos64.HighEvenGirth.ExplicitStatement
~~~

</details>

<a id="f08"></a>

**08 · Direct statement**  [`theorem_four_asymptotic`](../lean/Erdos64/TheoremFour.lean#L37)

The preceding explicit cutoff witnesses the existential order threshold. These are quantitative and asymptotic versions of one result.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.HighEvenGirth.theorem_four_asymptotic : Erdos64.HighEvenGirth.Statement
~~~

</details>

<a id="s4-5"></a>

## §4.5 · [Chapter](chapters/girth.en.md)

<a id="f09"></a>

**09 · Direct statement**  [`exists_power_free_density`](../lean/Erdos64/FixedGirthConclusion.lean#L9)

An absolute $D$ bounds the number of edges of every power-cycle-free finite simple graph by $D n$. The [density condition](../lean/Erdos64/FixedGirthGeneral.lean#L12) follows here from the ported Liu–Montgomery result. It is discharged before the final girth theorem.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.FixedOrdinaryGirth.exists_power_free_density : ∃ D, Erdos64.FixedOrdinaryGirth.PowerFreeDensity D
~~~

</details>

<a id="f10"></a>

**10 · Direct statement**  [`fixed_girth_general`](../lean/Erdos64/FixedGirthConclusion.lean#L24)

An absolute $g$ is chosen before the nonempty finite simple graph. Ordinary girth at least $g$ and minimum degree at least three imply a simple power cycle in that graph. Ordinary girth includes odd cycles. This alone does not prove the fixed even-girth statement of §4.6.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.FixedOrdinaryGirth.fixed_girth_general : ∃ g,
  ∀ {V : Type u_1} [inst : Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj],
    g ≤ G.girth → (∀ (v : V), 3 ≤ G.degree v) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f11"></a>

**11 · Direct statement**  [`linear_short_cycle_packing`](../lean/Erdos64/FixedGirthConclusion.lean#L31)

The length cap $L$ and positive $c$ are uniform in the graph. For minimum degree at least three and no power cycle one gets at least $cn$ disjoint [actual short-cycle supports](../lean/Erdos64/FixedGirthPacking.lean#L10). The [walk formulation](../lean/checks/section45/Paper45.lean#L56) also counts even members given any odd-cycle transversal. The packed cycles may include odd ones.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.FixedOrdinaryGirth.linear_short_cycle_packing : ∃ L c,
  0 < c ∧
    ∀ {V : Type u_1} [inst : Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj],
      (∀ (v : V), 3 ≤ G.degree v) →
        ¬Erdos64.HasPowerCycle G →
          ∃ P,
            (∀ s ∈ P, Erdos64.FixedOrdinaryGirth.ShortSupport G L s) ∧
              (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ c * ↑(Fintype.card V) ≤ ↑P.card
~~~

</details>

### Additional inputs for the prescribed-length window in §4.5

1. The [original-graph statement](../lean/checks/section45/Paper45.lean#L56) gives the fixed ordinary-girth theorem and the linear disjoint short-cycle packing for minimum degree at least three. It takes no prescribed length.
2. The [expansion branch](../lean/checks/section45/Paper45.lean#L107) assumes girth and order thresholds, degree bounds, two expansion estimates, a short cycle after small deletions and marks on cycles. It gives some power cycle, without a full interval of multiples of four around a prescribed center.
3. The [chain midpoint estimate](../lean/checks/section45/Paper45.lean#L161) starts with a finished chain. The [window conclusion](../lean/checks/section45/Paper45.lean#L178) starts with assembled ring segments, pairwise disjoint owned sets, consecutive joins and closure. For total base length $A$ and capacity $B$, it also requires $4\mid A$, $\lvert A+2B-P\rvert\le e$ and $r+e\le2B$. It then realizes every multiple of four at least three in $[P-r,P+r]$. Here $P$ need not be a power of two.

Obtaining all the required segments for the written target from the expansion-branch graph conditions still uses a written derivation. The direct statements in entries 10 and 11 stand independently. The even windows in §6.19 have a separate set of graph hypotheses.

<a id="s4-6"></a>

## §4.6 · [Chapter](chapters/girth.en.md)

<a id="f12"></a>

**12 · Intermediate step**  [`exists_even_cycle`](../lean/Erdos64/ShortTheta.lean#L56)

Given three edge-disjoint simple paths with the same ends meeting only there, choose a simple even cycle supported inside them of length at most their total size. Finding many such thetas or two exterior edges is outside this statement.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.exists_even_cycle : ∀ {V : Type u_1} {G : SimpleGraph V} (T : Erdos64.Theta G),
  ∃ v C, C.IsCycle ∧ Even C.length ∧ C.length ≤ T.size ∧ ∀ w ∈ C.support, w ∈ T.vertices
~~~

</details>

<a id="f13"></a>

**13 · Intermediate step**  [`pack_short_thetas_of_transversal_bound`](../lean/Erdos64/ShortTheta.lean#L178)

The input says every set hitting all thetas of size at most $M$ has more than $k$ vertices. The disjoint packing $P$ satisfies $(M-1)\lvert P\rvert>k$. The key linear hitting bound itself is not supplied by this lemma.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.pack_short_thetas_of_transversal_bound : ∀ {V : Type u_1} {G : SimpleGraph V} [Fintype V] (M k : ℕ),
  (∀ (X : Finset V), (∀ (s : Finset V), Erdos64.ShortThetaSupport G M s → ∃ v ∈ s, v ∈ X) → k < X.card) →
    ∃ P, (∀ s ∈ P, Erdos64.ShortThetaSupport G M s) ∧ (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ k < (M - 1) * P.card
~~~

</details>

<a id="f14"></a>

**14 · Intermediate step**  [`even_cycle_packing_of_thetas`](../lean/Erdos64/ShortTheta.lean#L191)

A given disjoint packing of short thetas yields as many disjoint even cycles under the same size bound. Combining this with the two preceding results still requires the short-theta hitting bound.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.even_cycle_packing_of_thetas : ∀ {V : Type u_1} {G : SimpleGraph V} {M : ℕ} (P : Finset (Finset V)),
  (∀ s ∈ P, Erdos64.ShortThetaSupport G M s) →
    (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) →
      ∃ Q,
        Q.card = P.card ∧
          (∀ s ∈ Q, ∃ v C, C.IsCycle ∧ Even C.length ∧ C.length ≤ M ∧ C.support.toFinset = s) ∧
            ∀ s ∈ Q, ∀ t ∈ Q, s ≠ t → Disjoint s t
~~~

</details>

<a id="f15"></a>

**15 · Intermediate step**  [`exists_bounded_theta_split`](../lean/Erdos64/ThetaSplitObstructions.lean#L118)

Assuming no theta of size at most $2L-1$, bivalent marks and specified forbidden short path lengths between marks, the split graph has maximum degree six and preserves the stated counts and exclusions at scale $L$. This does not directly pack short thetas in the input graph.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.exists_bounded_theta_split : ∀ {V : Type u_1} {G : SimpleGraph V} [inst : Fintype V]
  [inst_1 : DecidableRel G.Adj] (L : ℕ),
  (∀ (T : Erdos64.Theta G), 2 * L - 1 < T.size) →
    ∀ (marks : Set V),
      (∀ v ∈ marks, G.degree v = 2) →
        ∀ (forbidden : Set ℕ),
          (∀ {a b : V},
              a ∈ marks → b ∈ marks → a ≠ b → ∀ (p : G.Walk a b), p.IsPath → p.length ≤ L → p.length ∉ forbidden) →
            ∃ W x H x_1 M,
              (∀ (w : W), H.degree w ≤ 6) ∧
                (∀ w ∈ M, H.degree w = 2) ∧
                  Nat.card ↑M = Nat.card ↑marks ∧
                    Nat.card { w // H.degree w ≤ 2 ∧ w ∉ M } = Nat.card { v // G.degree v ≤ 2 ∧ v ∉ marks } ∧
                      H.edgeFinset.card = G.edgeFinset.card ∧
                        Fintype.card V ≤ Fintype.card W ∧
                          3 * Fintype.card W ≤ 3 * Fintype.card V + 2 * G.edgeFinset.card ∧
                            (∀ (T : Erdos64.Theta H), L < T.size) ∧
                              ∀ {a b : W},
                                a ∈ M →
                                  b ∈ M → a ≠ b → ∀ (p : H.Walk a b), p.IsPath → p.length ≤ L → p.length ∉ forbidden
~~~

</details>

<a id="f16"></a>

**16 · Intermediate step**  [`measurableSet_random_cactus_forest_adj`](../lean/Erdos64/ThetaRandomForest.lean#L109)

With measurability of adjacency, marks and random labels, the event that a pair remains adjacent after deleting the selected edges is measurable. This supplies neither the required probability estimate nor the final transversal bound.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.measurableSet_random_cactus_forest_adj : ∀ {V : Type u_1} {Ω : Type u_2} [inst : DecidableEq V]
  [inst_1 : MeasurableSpace Ω] [Countable V] (G : Ω → SimpleGraph V) (marks : Ω → Set V) (label : Ω → Sym2 V → ℝ),
  (∀ (a b : V), MeasurableSet {ω | (G ω).Adj a b}) →
    (∀ (a : V), MeasurableSet {ω | a ∈ marks ω}) →
      (∀ (e : Sym2 V), Measurable fun x => label x e) →
        ∀ (a b : V), MeasurableSet {ω | ((G ω).deleteEdges (Erdos64.cactusLabelCuts (G ω) (marks ω) (label ω))).Adj a b}
~~~

</details>

<a id="s4-8"></a>

## §4.8 · [Chapter](chapters/girth.en.md)

<a id="f17"></a>

**17 · Intermediate step**  [`apex_cycle_of_leaf_block`](../lean/Erdos64/ApexLeafBlock.lean#L152)

A block of at least three vertices comes with a root edge, host degree bounds, neighborhood closure away from the attachment and a series-parallel decomposition with a presentation condition. The result is a 4- or 8-cycle. Obtaining all those inputs from treewidth at most two after one deletion still uses the [written proof](notes/apex-partial-two-tree.en.md).

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ApexSeriesParallel.apex_cycle_of_leaf_block : ∀ {V : Type u_1} {H : SimpleGraph V} {B : Set V} {x : V}
  (a b : ↑B),
  H.Adj ↑a ↑b →
    x ∉ B →
      3 ≤ B.ncard →
        (∀ v ∈ B, 3 ≤ (H.neighborSet v).ncard) →
          (∀ u ∈ B, u ≠ ↑a → ∀ (v : V), H.Adj u v → v ≠ x → v ∈ B) →
            Erdos64.ApexSeriesParallel.Decomposition
                (fun P N => (∀ (u : ↑P.vertices), ↑u = ↑a → u = P.left ∨ u = P.right) ∧ P.Presents N)
                (Erdos64.ApexSeriesParallel.BlockPiece.root H B a b) →
              Erdos64.HasCycleLength H 4 ∨ Erdos64.HasCycleLength H 8
~~~

</details>

<a id="s5"></a>

## §5 · [Chapter](chapters/constructions.en.md)

<a id="f18"></a>

**18 · Direct statement**  [`isRegularOfDegree_three`](../lean/Erdos64/Witness370.lean#L20)

The simple graph on `Fin 370` defined from the designated edge list has degree three at every vertex. This proof uses native evaluation.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.Witness370.isRegularOfDegree_three : Erdos64.Witness370.graph.IsRegularOfDegree 3
~~~

</details>

<a id="f19"></a>

**19 · Direct statement**  [`hasCycleLength64`](../lean/Erdos64/Witness370.lean#L41)

The specified 64-step closed walk is verified to be a simple cycle. Existence does not exclude shorter cycles. Exclusion at $4,8,16,32$ uses further evidence.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.Witness370.hasCycleLength64 : Erdos64.HasCycleLength Erdos64.Witness370.graph 64
~~~

</details>

<a id="f20"></a>

**20 · Finite check**  [`base_census`](../lean/Erdos64/SpliceCertificate.lean#L142)

For the 8,862-vertex construction the 610-vertex base and labels pass the listed checks. The census through 21 returns $(101634,65)$ and a specified base cycle expands to 128. Local contributions for distinct ports are checked to be at least three. Transferring the census to all excluded lengths in the expanded graph uses a projection argument.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.SpliceCertificate.base_census : Array.size Erdos64.SpliceCertificate.base✝ = 610 ∧
  (Array.all Erdos64.SpliceCertificate.base✝¹ fun ns => ns.length == 3) = Bool.true ∧
    Erdos64.SpliceCertificate.choices✝.size = 610 ∧
      (Erdos64.SpliceCertificate.choices✝¹.all fun c => Decidable.decide (2 ≤ c) && Decidable.decide (c ≤ 7)) =
          Bool.true ∧
        (List.map (fun c => if c ≥ 5 then 15 else 7) Erdos64.SpliceCertificate.choices✝².toList).sum = 8862 ∧
          ((List.drop 2 Erdos64.SpliceCertificate.spectrumTable✝.toList).all fun table =>
                (List.range 9).all fun i =>
                  i / 3 == i % 3 || !table[i]!.isEmpty && table[i]!.all fun x => Decidable.decide (3 ≤ x)) =
              Bool.true ∧
            Erdos64.SpliceCertificate.census✝ Erdos64.SpliceCertificate.base✝² Erdos64.SpliceCertificate.choices✝³ 21 =
                (101634, 65) ∧
              Erdos64.SpliceCertificate.canExpand✝ Erdos64.SpliceCertificate.base✝³ Erdos64.SpliceCertificate.choices✝⁴
                  Erdos64.SpliceCertificate.cycle128✝ 128 =
                Bool.true
~~~

</details>

<a id="f21"></a>

**21 · Finite check**  [`base_census_9076`](../lean/Erdos64/SpliceCertificate.lean#L157)

For the 9,076-vertex construction the corresponding census on the 620-vertex base returns $(100037,65)$ and the specified expansion to 128 passes. The statement does not quantify over all simple cycles of the expanded graph. The same projection argument is needed.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.SpliceCertificate.base_census_9076 : Array.size Erdos64.SpliceCertificate.base9076✝ = 620 ∧
  (Array.all Erdos64.SpliceCertificate.base9076✝¹ fun ns => ns.length == 3) = Bool.true ∧
    Erdos64.SpliceCertificate.choices9076✝.size = 620 ∧
      (Erdos64.SpliceCertificate.choices9076✝¹.all fun c => Decidable.decide (2 ≤ c) && Decidable.decide (c ≤ 7)) =
          Bool.true ∧
        (List.map (fun c => if c ≥ 5 then 15 else 7) Erdos64.SpliceCertificate.choices9076✝².toList).sum = 9076 ∧
          Erdos64.SpliceCertificate.census✝ Erdos64.SpliceCertificate.base9076✝² Erdos64.SpliceCertificate.choices9076✝³
                21 =
              (100037, 65) ∧
            Erdos64.SpliceCertificate.canExpand✝ Erdos64.SpliceCertificate.base9076✝³
                Erdos64.SpliceCertificate.choices9076✝⁴ Erdos64.SpliceCertificate.cycle128_9076✝ 128 =
              Bool.true
~~~

</details>

<a id="f22"></a>

**22 · Finite check**  [`base_census_370`](../lean/Erdos64/SpliceCertificate.lean#L194)

For the 370-vertex construction the base census has cutoff 10 and returns $(162,33)$. The expanded edges agree with the distributed list. This says nothing about optimal choices on other bases.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.SpliceCertificate.base_census_370 : (Array.all Erdos64.SpliceCertificate.base370✝ fun ns => ns.length == 3) =
    Bool.true ∧
  (List.map (fun c => if c ≥ 5 then 15 else 7) Erdos64.SpliceCertificate.choices370✝.toList).sum = 370 ∧
    Erdos64.SpliceCertificate.census✝ Erdos64.SpliceCertificate.base370✝¹ Erdos64.SpliceCertificate.choices370✝¹ 10 =
        (162, 33) ∧
      Erdos64.SpliceCertificate.expandedEdges✝ Erdos64.SpliceCertificate.base370✝²
          Erdos64.SpliceCertificate.choices370✝² =
        Erdos64.SpliceCertificate.listedEdges370✝
~~~

</details>

<a id="f23"></a>

**23 · Finite check**  [`block_checks`](../lean/Erdos64/SpliceCertificate.lean#L207)

The internal forbidden-cycle tests on the two specified pieces both return false, finding no internal cycle of length $4,8,16,32,64$. Completeness of the enumeration and cycles crossing pieces require further reasoning. [Independent programs and data](computations.en.md) are listed separately.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.SpliceCertificate.block_checks : Erdos64.SpliceCertificate.hasForbiddenInternalCycle✝ Bool.false = Bool.false ∧
  Erdos64.SpliceCertificate.hasForbiddenInternalCycle✝¹ Bool.true = Bool.false
~~~

</details>

<a id="s6-8"></a>

## §6.8 · [Chapter](chapters/reductions.en.md)

<a id="f24"></a>

**24 · Direct statement**  [`bipartite_powerCycle_or_smaller_graph`](../lean/Erdos64/BipartiteCore.lean#L167)

The bipartite graph must contain a cycle and have at most three vertices of degree below three, counting isolated vertices and leaves. Either it has a power cycle or there is a strictly smaller nonempty simple graph of minimum degree at least three without one. The smaller graph need not be bipartite.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.bipartite_powerCycle_or_smaller_graph : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  G.IsBipartite →
    ¬G.IsAcyclic →
      Nat.card { v // Nat.card ↑(G.neighborSet v) < 3 } ≤ 3 →
        Erdos64.HasPowerCycle G ∨
          ∃ W x J,
            Nonempty W ∧
              ¬Erdos64.HasPowerCycle J ∧ (∀ (w : W), 3 ≤ Nat.card ↑(J.neighborSet w)) ∧ Nat.card W < Nat.card V
~~~

</details>

<a id="f25"></a>

**25 · Direct statement**  [`independent_ncard_lt_neighborhood`](../lean/Erdos64/BipartiteCore.lean#L255)

In a [global minimum-order counterexample](../lean/Erdos64/BipartiteCore.lean#L235) every nonempty independent set has a strictly larger neighborhood. Minimality ranges over all counterexamples, without restriction to cubic ones.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.independent_ncard_lt_neighborhood : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {I : Set V}, G.IsIndepSet I → I.Nonempty → I.ncard < (⋃ v ∈ I, G.neighborSet v).ncard
~~~

</details>

<a id="f26"></a>

**26 · Direct statement**  [`odd_cycle_after_deleting_edge`](../lean/Erdos64/BipartiteCore.lean#L411)

Deleting the unordered pair of any two vertices leaves an odd simple cycle. This includes arbitrary single-edge deletion. Removing all edges or all vertices of a triangle calls for further reasoning.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.odd_cycle_after_deleting_edge : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (u v : V), ∃ n, Odd n ∧ Erdos64.HasCycleLength (G.deleteEdges {s(u, v)}) n
~~~

</details>

<a id="s6-9"></a>

## §6.9 · [Chapter](chapters/separators.en.md)

<a id="f27"></a>

**27 · Direct statement**  [`equal_shores_of_vertex_deletion`](../lean/Erdos64/BipartiteCore.lean#L318)

Given two nonempty disjoint independent sets covering the graph after deleting $x$, their sizes agree and the original order is odd. The existence of such an $x$ is not deduced here.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.equal_shores_of_vertex_deletion : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {x : V} {U W : Set V},
      G.IsIndepSet U →
        G.IsIndepSet W → U.Nonempty → W.Nonempty → Disjoint U W → U ∪ W = {x}ᶜ → U.ncard = W.ncard ∧ Odd (Nat.card V)
~~~

</details>

<a id="f28"></a>

**28 · Direct statement**  [`four_cubic_neighbors_of_vertex_deletion`](../lean/Erdos64/VertexDeletion.lean#L123)

Under the given bipartition after deletion, $x$ has at least four neighbors of original degree exactly three on each side. Even together with the preceding entry this leaves the signed-graph decomposition for the odd-cycle dichotomy.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.four_cubic_neighbors_of_vertex_deletion : ∀ {V : Type u_1} [Fintype V]
  (G : SimpleGraph V),
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (x : V) {S T : Set V},
      G.IsIndepSet S →
        G.IsIndepSet T →
          Disjoint S T →
            S ∪ T = {x}ᶜ →
              4 ≤ {w | w ∈ G.neighborSet x ∩ S ∧ Nat.card ↑(G.neighborSet w) = 3}.ncard ∧
                4 ≤ {w | w ∈ G.neighborSet x ∩ T ∧ Nat.card ↑(G.neighborSet w) = 3}.ncard
~~~

</details>

<a id="f29"></a>

**29 · Direct statement**  [`odd_cycle_lengths_of_bipartite_vertex_deletion`](../lean/Erdos64/SplitOddCycles.lean#L151)

Under the deletion hypothesis two simple odd cycles are based at $x$, meet only at $x$ and have total length $2^k$. The stronger provisions for avoiding any specified cubic vertex, prescribing two edges or bounding the total are absent from this statement.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.odd_cycle_lengths_of_bipartite_vertex_deletion : ∀ {V : Type u_1} [Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (x : V) {S T : Set V},
      G.IsIndepSet S →
        G.IsIndepSet T →
          Disjoint S T →
            S ∪ T = {x}ᶜ →
              ∃ k p q,
                2 ≤ k ∧
                  p.IsCycle ∧
                    q.IsCycle ∧
                      Odd p.length ∧ Odd q.length ∧ p.length + q.length = 2 ^ k ∧ ∀ z ∈ p.support, z ∈ q.support → z = x
~~~

</details>

<a id="s6-10"></a>

## §6.10 · [Chapter](chapters/separators.en.md)

<a id="f30"></a>

**30 · Direct statement**  [`dyadic_paths_in_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L296)

If $R=N(I)$ has one more vertex than the independent set $I$, the [incidence graph alone](../lean/Erdos64/TwoStepExtension.lean#L247) admits simple paths of lengths $2^j$ and $2^k-2$ between the same prescribed distinct $a,b\in R$. The exponents are separate and disjoint interiors are not required. The bounds $2^j\le2\lfloor(2t+2)/3\rfloor$, $2^k\le2\lfloor(2t+4)/3\rfloor$ in the text are absent from this declaration.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.dyadic_paths_in_tight_independent_incidence : ∀ {V : Type u_1} [Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {I : Set V},
      G.IsIndepSet I →
        (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1 →
          ∀ (a b : ↑(⋃ v ∈ I, G.neighborSet v)),
            a ≠ b →
              have H := Erdos64.ShortCycleReductions.independentIncidence G I (⋃ v ∈ I, G.neighborSet v);
              ∃ j k p q, 2 ≤ j ∧ 2 ≤ k ∧ p.IsPath ∧ q.IsPath ∧ p.length = 2 ^ j ∧ q.length + 2 = 2 ^ k
~~~

</details>

<a id="f31"></a>

**31 · Direct statement**  [`odd_cycles_through_edge_of_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L310)

If the specified $a,b$ are adjacent in the original graph, that same edge lies on simple cycles of lengths $2^j+1$ and $2^k-1$. No choice of additional prescribed edges follows from this.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.odd_cycles_through_edge_of_tight_independent_incidence : ∀ {V : Type u_1} [Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {I : Set V},
      G.IsIndepSet I →
        (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1 →
          ∀ (a b : ↑(⋃ v ∈ I, G.neighborSet v)),
            G.Adj ↑a ↑b →
              ∃ j k c d,
                2 ≤ j ∧
                  2 ≤ k ∧
                    c.IsCycle ∧
                      d.IsCycle ∧
                        s(↑a, ↑b) ∈ c.edges ∧ s(↑a, ↑b) ∈ d.edges ∧ c.length = 2 ^ j + 1 ∧ d.length = 2 ^ k - 1
~~~

</details>

<a id="f32"></a>

**32 · Direct statement**  [`crossing_neighbor_budget`](../lean/Erdos64/TwoStepExtension.lean#L340)

For any nonempty $A$, the numbers of outside vertices with at least two and at least three neighbors in $A$ sum to at most $2\lvert A\rvert-2$. This count does not by itself construct terminal paths avoiding several vertices simultaneously.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.crossing_neighbor_budget : ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (A : Set V),
      A.Nonempty →
        {w | w ∈ Aᶜ ∧ 2 ≤ (G.neighborSet w ∩ A).ncard}.ncard + {w | w ∈ Aᶜ ∧ 3 ≤ (G.neighborSet w ∩ A).ncard}.ncard ≤
          2 * A.ncard - 2
~~~

</details>

<a id="f33"></a>

**33 · Intermediate step**  [`exists_even_returns`](../lean/Erdos64/EvenReturns.lean#L40)

A neighbor set $S$ must have the specified monochromatic return under every coloring of every $a$-subset. At least $\lvert S\rvert-a+3$ neighbors then give two near-power even cycles through their respective common edge with different returns at $x$. Deriving the coloring hypothesis from the graph is separate.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.TwoColourReturns.exists_even_returns : ∀ {V : Type u_1} {G : SimpleGraph V} {x : V} {S : Finset V} {a : ℕ},
  (∀ w ∈ S, G.Adj x w) →
    a ≤ S.card →
      (∀ D ⊆ S,
          D.card = a →
            ∀ (f : V → Bool),
              (∃ u ∈ D,
                  ∃ v ∈ D,
                    f u = Bool.false ∧
                      f v = Bool.false ∧ (Erdos64.TwoColourReturns.returnGraph G x fun k => 2 ^ k).Adj u v) ∨
                ∃ u ∈ D,
                  ∃ v ∈ D,
                    f u = Bool.true ∧
                      f v = Bool.true ∧ (Erdos64.TwoColourReturns.returnGraph G x fun k => 2 ^ k - 4).Adj u v) →
        ∃ W ⊆ S,
          S.card - a + 3 ≤ W.card ∧
            ∀ w ∈ W,
              ∃ r ∈ S,
                ∃ b ∈ S,
                  ∃ (hr : G.Adj x w) (hr' : G.Adj r x) (hb' : G.Adj b x),
                    ∃ p q i j,
                      r ≠ b ∧
                        2 ≤ i ∧
                          2 ≤ j ∧
                            (SimpleGraph.Walk.cons hr (p.concat hr')).IsCycle ∧
                              (SimpleGraph.Walk.cons hr (q.concat hb')).IsCycle ∧
                                s(x, r) ∈ (SimpleGraph.Walk.cons hr (p.concat hr')).edges ∧
                                  s(x, r) ∉ (SimpleGraph.Walk.cons hr (q.concat hb')).edges ∧
                                    (SimpleGraph.Walk.cons hr (p.concat hr')).length = 2 ^ i + 2 ∧
                                      (SimpleGraph.Walk.cons hr (q.concat hb')).length = 2 ^ j - 2
~~~

</details>

<a id="f34"></a>

**34 · Intermediate step**  [`count_separated_returns`](../lean/Erdos64/SeparatedReturns.lean#L127)

Each $a$-subset must contain a blue edge and satisfy [ForcedRed](../lean/Erdos64/SeparatedReturns.lean#L49). [Separated](../lean/Erdos64/SeparatedReturns.lean#L95) requires two distinct partners and different first steps, without requiring disjoint interiors. Establishing the inputs and closing up to the full graph consequence are distinct steps.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.TwoColourReturns.count_separated_returns : ∀ {V : Type u_1} {G : SimpleGraph V} {x : V} {S : Finset V} {a : ℕ},
  a ≤ S.card →
    (∀ D ⊆ S, D.card = a → ∃ u ∈ D, ∃ v ∈ D, (Erdos64.TwoColourReturns.returnGraph G x fun k => 2 ^ k - 4).Adj u v) →
      (∀ D ⊆ S,
          D.card = a →
            Erdos64.TwoColourReturns.ForcedRed (Erdos64.TwoColourReturns.returnGraph G x fun k => 2 ^ k)
              (Erdos64.TwoColourReturns.returnGraph G x fun k => 2 ^ k - 4) D
              (Erdos64.TwoColourReturns.Separated G x D)) →
        ∃ W ⊆ S, S.card - a + 3 ≤ W.card ∧ ∀ w ∈ W, Erdos64.TwoColourReturns.Separated G x S w
~~~

</details>

<a id="s6-11"></a>

## §6.11 · [Chapter](chapters/separators.en.md)

<a id="f35"></a>

**35 · Direct statement**  [`small_shore_near_dyadic_cycle`](../lean/Erdos64/NearDyadicShore.lean#L626)

A nonempty $D$ maps injectively by a graph homomorphism to a minimum counterexample, with $m<n$, $2m-3<n$, internal minimum degree at least two and at most two bivalent vertices. It contains a cycle of length $P+1$ or $P+3$ for $4\le P=2^j\le m-1$. Even the connectivity hypothesis of the text is unnecessary in this declaration.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.small_shore_near_dyadic_cycle : ∀ {V W : Type u_1} [Finite V] [Fintype W]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (D : SimpleGraph W) (f : D →g G),
      Function.Injective ⇑f →
        Nonempty W →
          2 * Nat.card W - 3 < Nat.card V →
            Nat.card W < Nat.card V →
              (∀ (x : W), 2 ≤ Nat.card ↑(D.neighborSet x)) →
                Nat.card { x // Nat.card ↑(D.neighborSet x) = 2 } ≤ 2 →
                  ∃ j ≥ 2,
                    2 ^ j ≤ Nat.card W - 1 ∧
                      (Erdos64.HasCycleLength D (2 ^ j + 1) ∨ Erdos64.HasCycleLength D (2 ^ j + 3))
~~~

</details>

<a id="f36"></a>

**36 · Direct statement**  [`near_dyadic_cycles_of_cut_vertex`](../lean/Erdos64/NearDyadicShore.lean#L797)

If deletion leaves at least two components, there are exactly two, of order $(n-1)/2$ each. Each contains the preceding kind of odd cycle, possibly with different powers. The deleted vertex belongs to neither shore.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.near_dyadic_cycles_of_cut_vertex : ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (v : V),
      (∃ C D, C ≠ D) →
        ∃ C D,
          C ≠ D ∧
            (∀ (E : (SimpleGraph.induce {v}ᶜ G).ConnectedComponent), E = C ∨ E = D) ∧
              ∀ (E : (SimpleGraph.induce {v}ᶜ G).ConnectedComponent),
                2 * (Erdos64.ShortCycleReductions.componentShore G v E).ncard + 1 = Nat.card V ∧
                  ∃ j ≥ 2,
                    2 ^ j ≤ (Erdos64.ShortCycleReductions.componentShore G v E).ncard - 1 ∧
                      (Erdos64.HasCycleLength (SimpleGraph.induce (Erdos64.ShortCycleReductions.componentShore G v E) G)
                          (2 ^ j + 1) ∨
                        Erdos64.HasCycleLength
                          (SimpleGraph.induce (Erdos64.ShortCycleReductions.componentShore G v E) G) (2 ^ j + 3))
~~~

</details>

<a id="f37"></a>

**37 · Direct statement**  [`near_dyadic_cycles_of_disjoint_two_port_blocks`](../lean/Erdos64/NearDyadicShore.lean#L920)

For disjoint nonempty blocks every crossing edge must use one of two designated positions in its block and each vertex has at most one exterior neighbor. Each block of at most half the order has the stated odd cycle. At most one block is larger than half.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.near_dyadic_cycles_of_disjoint_two_port_blocks : ∀ {V : Type u_1} [Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {I : Type u_2} (S : I → Set V),
      (∀ (i : I), (S i).Nonempty) →
        (Pairwise fun i j => Disjoint (S i) (S j)) →
          ∀ (port : I → Bool → V),
            (∀ (i : I) ⦃x y : V⦄, x ∈ S i → y ∉ S i → G.Adj x y → x = port i Bool.false ∨ x = port i Bool.true) →
              (∀ (i : I) ⦃x y z : V⦄, x ∈ S i → y ∉ S i → z ∉ S i → G.Adj x y → G.Adj x z → y = z) →
                (∀ (i : I),
                    2 * (S i).ncard ≤ Nat.card V →
                      ∃ j ≥ 2,
                        2 ^ j ≤ (S i).ncard - 1 ∧
                          (Erdos64.HasCycleLength (SimpleGraph.induce (S i) G) (2 ^ j + 1) ∨
                            Erdos64.HasCycleLength (SimpleGraph.induce (S i) G) (2 ^ j + 3))) ∧
                  ∀ (i j : I), Nat.card V < 2 * (S i).ncard → Nat.card V < 2 * (S j).ncard → i = j
~~~

</details>

<a id="s6-12"></a>

## §6.12 · [Chapter](chapters/separators.en.md)

<a id="f38"></a>

**38 · Intermediate step**  [`order_bound_of_cyclic_sumset`](../lean/Erdos64/BlockLengthIntervals.lean#L495)

The conclusion $n\le 2^{\lfloor M/2\rfloor+8}M^5$ matches the text. Its inputs are integer spectra with extrema, short and odd differences, power avoidance of the full sumset, a replication-scale condition and power attainment for every proper subfamily of at least three pieces. Deducing these inputs from graph cuts and minimality remains written.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.CyclicBlockCompression.order_bound_of_cyclic_sumset : ∀ {ι : Type u_1} [DecidableEq ι] {D : ι → Set ℕ}
  {s : Finset ι} {n M : ℕ} (a b : ι → ℕ),
  n ≤ M * s.card →
    (∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i) →
      (∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M) →
        (∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i) →
          (∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d) →
            (∀ j ≥ 2, 2 ^ j ∉ Erdos64.CyclicBlockCompression.sumset D s) →
              (∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i) →
                (∀ t ⊂ s, 3 ≤ t.card → ∃ j ≥ 2, 2 ^ j ∈ Erdos64.CyclicBlockCompression.sumset D t) →
                  n ≤ 2 ^ (M / 2 + 8) * M ^ 5
~~~

</details>

<a id="f39"></a>

**39 · Intermediate step**  [`order_bound_of_ne_twice`](../lean/Erdos64/BlockLengthIntervals.lean#L554)

Under the corresponding spectrum and replication conditions, assuming every $b_i\ne2a_i$ yields $n\le3M^2(M+1)$. Excluding equality using cubic structure is outside this arithmetic theorem.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.CyclicBlockCompression.order_bound_of_ne_twice : ∀ {ι : Type u_1} [DecidableEq ι] {D : ι → Set ℕ}
  {s : Finset ι} {n M : ℕ} (a b : ι → ℕ),
  n ≤ M * s.card →
    (∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i) →
      (∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M) →
        (∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i) →
          (∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d) →
            (∀ j ≥ 2, 2 ^ j ∉ Erdos64.CyclicBlockCompression.sumset D s) →
              (∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i) →
                (∀ i ∈ s, b i ≠ 2 * a i) → n ≤ 3 * M ^ 2 * (M + 1)
~~~

</details>

<a id="s6-13"></a>

## §6.13 · [Chapter](chapters/separators.en.md)

<a id="f40"></a>

**40 · Direct statement**  [`exists_dyadic_cycle_family_avoiding_edge`](../lean/Erdos64/CycleDeletion.lean#L332)

For a connected graph of minimum degree at least three and cycle rank $r$ with $P=2^k<r\le2P$, every specified edge can be avoided by an edge-disjoint family of simple cycles of total length $P$ or $2P$. Several cycles are allowed. The asymptotic vertex-disjoint strengthening for general graphs and a merger into a single cycle are outside this result.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.exists_dyadic_cycle_family_avoiding_edge : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  ∀ e ∈ G.edgeSet,
    G.Connected →
      ∀ (k r : ℕ),
        (∀ (v : V), 3 ≤ G.degree v) →
          r + Fintype.card V = G.edgeFinset.card + 1 →
            2 ^ k < r ∧ r ≤ 2 * 2 ^ k →
              ∃ F,
                (∀ E ∈ F, ∃ x c, c.IsCycle ∧ E = c.edges.toFinset ∧ c.length = E.card) ∧
                  (↑F).PairwiseDisjoint id ∧ (∀ E ∈ F, e ∉ E) ∧ (∑ E ∈ F, E.card = 2 ^ k ∨ ∑ E ∈ F, E.card = 2 * 2 ^ k)
~~~

</details>

<a id="s6-14"></a>

## §6.14 · [Chapter](chapters/factors.en.md)

<a id="f41"></a>

**41 · Direct statement**  [`theorem_six_fourteen`](../lean/Erdos64/ApexBlockReduction.lean#L215)

In a minimum counterexample with $x$ on every odd cycle, $d(x)\ge10$ when all other vertices are cubic and $d(x)\ge11$ when exactly one other vertex has degree above three. For $d(x)=8$ or 9 at least two others have high degree. The finite classification in this proof uses native evaluation.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.EightNeighborApex.theorem_six_fourteen : ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V),
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (x : V),
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → x ∈ p.support) →
        ((∀ (v : V), v ≠ x → Nat.card ↑(G.neighborSet v) = 3) → 10 ≤ Nat.card ↑(G.neighborSet x)) ∧
          (∀ (y : V),
              y ≠ x →
                4 ≤ Nat.card ↑(G.neighborSet y) →
                  (∀ (v : V), v ≠ x → v ≠ y → Nat.card ↑(G.neighborSet v) = 3) → 11 ≤ Nat.card ↑(G.neighborSet x)) ∧
            (Nat.card ↑(G.neighborSet x) = 8 ∨ Nat.card ↑(G.neighborSet x) = 9 →
              ∃ y, y ≠ x ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ 4 ≤ Nat.card ↑(G.neighborSet y) ∧ 4 ≤ Nat.card ↑(G.neighborSet z))
~~~

</details>

<a id="s6-15"></a>

## §6.15 · [Chapter](chapters/factors.en.md)

<a id="f42"></a>

**42 · Direct statement**  [`theorem_six_fifteen`](../lean/Erdos64/SchurBoundaryClassification.lean#L251)

When all other vertices are cubic, the lower bound improves to twelve. At equality for every bipartition after deletion the [actual Schur complement](../lean/Erdos64/SchurTranspose.lean#L10) is defined from the graph. Row and column bijections describe every support column, giving a 10-cycle and a disjoint edge. This proof has no native dependency. The order bounds 269 and 359 use further written and computational steps.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.EightNeighborApex.theorem_six_fifteen : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  (m : Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G) (x : V),
  (∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → x ∈ p.support) →
    ∀ (cubic : ∀ (v : V), v ≠ x → Nat.card ↑(G.neighborSet v) = 3),
      (SimpleGraph.induce {x}ᶜ G).IsBipartite ∧
        12 ≤ Nat.card ↑(G.neighborSet x) ∧
          (Nat.card ↑(G.neighborSet x) = 12 →
            ∀ (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U) (cover : W ∪ U = {x}ᶜ),
              let T := fun u => G.Adj (↑u) x;
              let S := fun w => G.Adj (↑w) x;
              let adj := fun u w => G.Adj ↑u ↑w;
              have inv := ⋯;
              have K := Erdos64.EightNeighborApex.boundarySchur adj T S inv;
              ∃ idx col,
                (∀ (k : Fin 5),
                    K (Pi.single (col (Sum.inl k)) 1) =
                      Erdos64.EightNeighborApex.edgeCode (Option.some (idx (Sum.inl k)))
                        (Option.some (idx (Sum.inl (k + 1))))) ∧
                  ∀ (h : Fin 1),
                    K (Pi.single (col (Sum.inr h)) 1) =
                      Erdos64.EightNeighborApex.edgeCode Option.none (Option.some (idx (Sum.inr h))))
~~~

</details>

<a id="s6-16"></a>

## §6.16 · [Chapter](chapters/factors.en.md)

<a id="f43"></a>

**43 · Finite check**  [`no_paired_admissible`](../lean/Erdos64/FiveBitLabels.lean#L43)

For five-bit sets and any exterior weight this excludes simultaneous [admissibility](../lean/Erdos64/FiveBitLabels.lean#L16) before and after the specified flip. The finite statement does not quantify over the original graph. Deriving the label conditions and the bound 13 with one other high-degree vertex still use written proofs.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.FiveBitLabels.no_paired_admissible : ∀ (p d : Erdos64.FiveBitLabels.Label) (i : Fin 5) (r : ℕ),
  ¬(Erdos64.FiveBitLabels.admissible p d r ∧
      Erdos64.FiveBitLabels.admissible (symmDiff p {i}) (symmDiff d (Finset.univ.erase i)) r)
~~~

</details>

<a id="s6-17"></a>

## §6.17 · [Chapter](chapters/factors.en.md)

<a id="f44"></a>

**44 · Direct statement**  [`half_integral_two_factor_after_vertex_deletion`](../lean/Erdos64/SpanningFactors.lean#L203)

After arbitrary single-vertex deletion the induced graph has symmetric weights $0,1/2,1$, zero off edges and summing to two at each vertex. A half-integral fractional 2-factor does not imply an integral one here.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.half_integral_two_factor_after_vertex_deletion : ∀ {V : Type u_1} [inst : Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (x : V),
      let U := {x}ᶜ;
      have H := SimpleGraph.induce U G;
      ∃ w,
        (∀ (u v : ↑U), w u v = w v u) ∧
          (∀ (u v : ↑U), ¬H.Adj u v → w u v = 0) ∧
            (∀ (u v : ↑U), w u v = 0 ∨ w u v = 1 / 2 ∨ w u v = 1) ∧ ∀ (v : ↑U), ∑ u, w v u = 2
~~~

</details>

<a id="f45"></a>

**45 · Direct statement**  [`half_integral_two_factor_with_edge_weight`](../lean/Erdos64/SpanningFactors.lean#L247)

In the original graph one may prescribe weight zero or one on any one specified edge of a half-integral fractional 2-factor. The factor may depend on the edge and choice. Multiple simultaneous prescriptions are outside this claim.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.half_integral_two_factor_with_edge_weight : ∀ {V : Type u_1} [inst : Fintype V]
  {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {a b : V},
      G.Adj a b →
        ∀ k ≤ 1,
          ∃ w,
            (∀ (u v : V), w u v = w v u) ∧
              (∀ (u v : V), ¬G.Adj u v → w u v = 0) ∧
                (∀ (u v : V), w u v = 0 ∨ w u v = 1 / 2 ∨ w u v = 1) ∧ (∀ (v : V), ∑ u, w v u = 2) ∧ w a b = ↑k
~~~

</details>

<a id="f46"></a>

**46 · Direct statement**  [`strict_fractional_two_factor`](../lean/Erdos64/SpanningFactors.lean#L384)

One fractional 2-factor has weights strictly between zero and one on every actual edge. Half-integrality is not imposed here.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.strict_fractional_two_factor : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V},
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∃ w,
      (∀ (u v : V), w u v = w v u) ∧
        (∀ (u v : V), ¬G.Adj u v → w u v = 0) ∧
          (∀ (u v : V), G.Adj u v → 0 < w u v ∧ w u v < 1) ∧ ∀ (v : V), ∑ u, w v u = 2
~~~

</details>

<a id="f47"></a>

**47 · Direct statement**  [`exists_optimal_path_decomposition_independent_endpoints`](../lean/Erdos64/OptimalPathDecomposition.lean#L441)

Minimize the [number of acyclic components](../lean/Erdos64/PathComponentDeficit.lean#L97) over all spanning subgraphs of maximum degree at most two, counting isolated vertices. An optimum exists without isolates, having exactly $2p$ degree-one vertices independent in the original graph.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_independent_endpoints : ∀ {V : Type u_1}
  {G : SimpleGraph V} [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∃ J ≤ G,
      (∀ (v : V), 1 ≤ (J.neighborSet v).ncard ∧ (J.neighborSet v).ncard ≤ 2) ∧
        IsLeast
            {k |
              ∃ H ≤ G, (∀ (v : V), (H.neighborSet v).ncard ≤ 2) ∧ k = Erdos64.ShortCycleReductions.pathComponentCount H}
            (Erdos64.ShortCycleReductions.pathComponentCount J) ∧
          G.IsIndepSet {v | (J.neighborSet v).ncard = 1} ∧
            {v | (J.neighborSet v).ncard = 1}.ncard = 2 * Erdos64.ShortCycleReductions.pathComponentCount J
~~~

</details>

<a id="f48"></a>

**48 · Direct statement**  [`exists_separated_induced_odd_cycles_of_positive_path_count`](../lean/Erdos64/FactorTutteBarrier.lean#L1444)

For the above minimum $p>0$ the result gives $2p+2$ actual odd simple cycles. Every host edge within one support is a cycle edge, and different supports are disjoint with no joining edges. This proves a packing lower bound, without asserting exact optimality.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.exists_separated_induced_odd_cycles_of_positive_path_count : ∀ {V : Type u_1}
  {G : SimpleGraph V} [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (p : ℕ),
      IsLeast
          {k |
            ∃ J ≤ G, (∀ (v : V), (J.neighborSet v).ncard ≤ 2) ∧ k = Erdos64.ShortCycleReductions.pathComponentCount J}
          p →
        0 < p →
          ∃ base C,
            (∀ (i : Fin (2 * p + 2)),
                (C i).IsCycle ∧
                  Odd (C i).length ∧
                    ∀ (x y : V), x ∈ (C i).support → y ∈ (C i).support → G.Adj x y → s(x, y) ∈ (C i).edges) ∧
              ∀ (i j : Fin (2 * p + 2)),
                i ≠ j → (C i).support.Disjoint (C j).support ∧ ∀ x ∈ (C i).support, ∀ y ∈ (C j).support, ¬G.Adj x y
~~~

</details>

<a id="f49"></a>

**49 · Direct statement**  [`least_half_integral_two_factor_odd_cycle_count_of_minimal`](../lean/Erdos64/FactorHalfWeightLift.lean#L917)

Among half-integral fractional 2-factors [whose half-weight edges are exactly disjoint odd cycles](../lean/Erdos64/FactorHalfWeightLift.lean#L766), the least number of these cycles is $2p$. The specified structure of the half-weight edges is part of the optimization problem.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.least_half_integral_two_factor_odd_cycle_count_of_minimal : ∀ {V : Type u_1}
  {G : SimpleGraph V} [inst : Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (p : ℕ),
      IsLeast
          {k |
            ∃ J ≤ G, (∀ (v : V), (J.neighborSet v).ncard ≤ 2) ∧ k = Erdos64.ShortCycleReductions.pathComponentCount J}
          p →
        IsLeast {n | Erdos64.ShortCycleReductions.HasHalfIntegralTwoFactorWithOddCycles G n} (2 * p)
~~~

</details>

<a id="f50"></a>

**50 · Direct statement**  [`exists_optimal_path_decomposition_with_prescribed_cycle_endpoints`](../lean/Erdos64/FactorHalfWeightLift.lean#L1065)

First fix one family of $2p$ disjoint induced odd cycles with no edges between them. Then choose any vertex on each. For every such choice there is an optimal decomposition with exactly $p$ paths whose endpoint set is precisely the chosen set. The arbitrary choices are not made on all $2p+2$ cycles of entry 48.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_with_prescribed_cycle_endpoints : ∀ {V : Type u_1}
  {G : SimpleGraph V} [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (p : ℕ),
      IsLeast
          {k |
            ∃ J ≤ G, (∀ (v : V), (J.neighborSet v).ncard ≤ 2) ∧ k = Erdos64.ShortCycleReductions.pathComponentCount J}
          p →
        ∃ base C,
          (∀ (k : Fin (2 * p)), (C k).IsCycle ∧ Odd (C k).length) ∧
            (∀ (i j : Fin (2 * p)), i ≠ j → (C i).support.Disjoint (C j).support) ∧
              (∀ (k : Fin (2 * p)), ∀ u ∈ (C k).support, ∀ v ∈ (C k).support, G.Adj u v → s(u, v) ∈ (C k).edges) ∧
                (∀ (i j : Fin (2 * p)), i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬G.Adj u v) ∧
                  ∀ (pick : Fin (2 * p) → V),
                    (∀ (k : Fin (2 * p)), pick k ∈ (C k).support) →
                      ∃ J ≤ G,
                        Erdos64.ShortCycleReductions.pathComponentCount J = p ∧
                          ∀ (v : V), (J.neighborSet v).ncard = if v ∈ Set.range pick then 1 else 2
~~~

</details>

<a id="s6-18"></a>

## §6.18 · [Chapter](chapters/factors.en.md)

<a id="f51"></a>

**51 · Direct statement**  [`lift_simple_quotient_cycle_fourfold`](../lean/Erdos64/SmallThetaFactors.lean#L721)

On the given simple quotient cycle of length $k\ge4$, each piece must have [one of three arm patterns](../lean/Erdos64/SmallThetaFactors.lean#L203). Entry and exit must be distinct nonpoles linked along the cycle by actual edges. The conclusion gives a simple cycle of length $4k$ and its support. A full perfect matching is unnecessary here. The lift does not extend by this statement to every shape on at most seven vertices.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.lift_simple_quotient_cycle_fourfold : ∀ {V : Type u_1} {I : Type u_2} {G : SimpleGraph V}
  {T : I → Erdos64.Theta G} (M : G.Subgraph) (J : SimpleGraph I),
  (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
    ∀ {b : I} (Q : J.Walk b b),
      Q.IsCycle →
        4 ≤ Q.length →
          ∀ (entry exit : I → V),
            (∀ i ∈ Q.support.tail, ∃ s order, ∀ (a : Fin 3), ((T i).route (order a)).length = s.armLength a) →
              (∀ i ∈ Q.support.tail, entry i ∈ (T i).vertices ∧ exit i ∈ (T i).vertices) →
                (∀ i ∈ Q.support.tail, entry i ≠ (T i).left ∧ entry i ≠ (T i).right) →
                  (∀ i ∈ Q.support.tail, exit i ≠ (T i).left ∧ exit i ≠ (T i).right) →
                    (∀ i ∈ Q.support.tail, entry i ≠ exit i) →
                      (∀ d ∈ Q.darts, M.Adj (exit d.toProd.1) (entry d.toProd.2)) →
                        ∃ routes,
                          (∀ i ∈ Q.support.tail, (routes i).entry = entry i ∧ (routes i).exit = exit i) ∧
                            (List.map (fun i => (routes i).walk.length + 1) Q.support.tail).sum = 4 * Q.length ∧
                              ∃ a C,
                                C.IsCycle ∧
                                  C.length = 4 * Q.length ∧
                                    C.support.tail =
                                      (List.map (fun i => (routes i).walk.support) Q.support.tail).flatten
~~~

</details>

<a id="f52"></a>

**52 · Direct statement**  [`hasPowerCycle_of_port_perfect_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L830)

For a finite nonempty family of disjoint thetas of order at most seven, a [perfect matching](../lean/Erdos64/SmallThetaQuotient.lean#L165) covers exactly the nonpoles and uses no arm edge. Pairs within a piece and parallel quotient edges are allowed. There is no assumption excluding 4-cycles or extra vertices and edges in the host.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.hasPowerCycle_of_port_perfect_matching : ∀ {V I : Type u_1} {G : SimpleGraph V} {T : I → Erdos64.Theta G}
  [Finite I] [Nonempty I] {M : G.Subgraph},
  Erdos64.Theta.IsPortPerfectMatching T M →
    (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
      (∀ (i : I), (T i).vertices.ncard ≤ 7) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f53"></a>

**53 · Direct statement**  [`hasPowerCycle_of_partial_port_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L845)

The partial matching needs an external edge, at most one per pair of pieces and a [compliant exit](../lean/Erdos64/SmallThetaQuotient.lean#L176) for every actual incoming edge. The turn must realize a whole compliant set of contributions. The existence of an external edge or an arbitrary exit alone does not meet the hypotheses.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.hasPowerCycle_of_partial_port_matching : ∀ {V I : Type u_1} {G : SimpleGraph V} {T : I → Erdos64.Theta G}
  [Finite I] {M : G.Subgraph},
  M.IsMatching →
    (∀ {x y : V}, M.Adj x y → ∀ (i : I) (j : Fin 3), s(x, y) ∉ ((T i).route j).edges) →
      (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
        (∀ (i : I), (T i).vertices.ncard ≤ 7) →
          (∀ (d e : Erdos64.Theta.QuotientConnector T M),
              d.source = e.target → d.target = e.source → s(d.exit, d.entry) = s(e.exit, e.entry)) →
            Nonempty (Erdos64.Theta.QuotientConnector T M) →
              (∀ (incoming : Erdos64.Theta.QuotientConnector T M), ∃ outgoing, outgoing.Follows incoming) →
                Erdos64.HasPowerCycle G
~~~

</details>

<a id="f54"></a>

**54 · Direct statement**  [`simple_quotient_not_minDegree_three`](../lean/Erdos64/SmallThetaQuotient.lean#L113)

In a minimum counterexample take a nonempty family of disjoint thetas of order at most seven. Realize the edges of a simple quotient on actual ports by one matching. Some quotient vertex has degree below three. Entry 53’s compliance condition is unnecessary. Degrees counting parallel edges are outside this conclusion.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.simple_quotient_not_minDegree_three : ∀ {V I : Type u_1} {G : SimpleGraph V} {T : I → Erdos64.Theta G}
  [Finite V] [Fintype I] [Nonempty I],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (M : G.Subgraph),
      M.IsMatching →
        ∀ (J : SimpleGraph I),
          (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
            (∀ (i : I), (T i).vertices.ncard ≤ 7) →
              ∀ (port : {i j : I} → J.Adj i j → V),
                (∀ {i j : I} (h : J.Adj i j), port h ∈ (T i).vertices ∧ port h ≠ (T i).left ∧ port h ≠ (T i).right) →
                  (∀ {i j : I} (h : J.Adj i j), M.Adj (port h) (port ⋯)) → ¬∀ (i : I), 3 ≤ (J.neighborSet i).ncard
~~~

</details>

<a id="f55"></a>

**55 · Direct statement**  [`logarithmic_power_cycle_of_124_factor`](../lean/Erdos64/SmallThetaBranching.lean#L2313)

All $m$ pieces have arm lengths $(1,2,4)$ up to an independent permutation in each piece, with the matching of entry 52. Some cycle has length $2^k\le48(\lceil\log_2(m+1)\rceil+1)$ for $k\ge2$. The logarithmic bound for mixtures uses a separate argument.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor : ∀ {V I : Type u_1} {G : SimpleGraph V} [Finite I]
  [Nonempty I] (T : I → Erdos64.Theta G) (order : I → Equiv.Perm (Fin 3)),
  (∀ (i : I) (k : Fin 3), ((T i).route ((order i) k)).length = Erdos64.Theta.SmallShape.arms124.armLength k) →
    (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
      ∀ {M : G.Subgraph},
        Erdos64.Theta.IsPortPerfectMatching T M →
          ∃ k ≥ 2, Erdos64.HasCycleLength G (2 ^ k) ∧ 2 ^ k ≤ 48 * (Nat.clog 2 (Nat.card I + 1) + 1)
~~~

</details>

<a id="f56"></a>

**56 · Direct statement**  [`exists_124_factor_with_power_cycle_lower_bound`](../lean/Erdos64/SmallThetaLower.lean#L834)

For each $g\ge4$ there is some $g\le m\le8\cdot3^g$ and a witness covered by $m$ pieces with $\lfloor\log_3 m\rfloor\le g+1$. Power cycles exist and each has length at least $g$. This gives the lower bound for unboundedly many orders, without prescribing $m$.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound : ∀ (g : ℕ),
  4 ≤ g →
    ∃ m G T M,
      g ≤ m ∧
        m ≤ 8 * 3 ^ g ∧
          Nat.log 3 m ≤ g + 1 ∧
            (∀ (i j : Fin m), i ≠ j → Disjoint (T i).vertices (T j).vertices) ∧
              (∀ (x : Fin m × Fin 6), ∃ i, x ∈ (T i).vertices) ∧
                (∀ (i : Fin m) (k : Fin 3), ((T i).route k).length = Erdos64.Theta.SmallShape.arms124.armLength k) ∧
                  Erdos64.Theta.IsPortPerfectMatching T M ∧
                    Erdos64.HasPowerCycle G ∧ ∀ k ≥ 2, Erdos64.HasCycleLength G (2 ^ k) → g ≤ 2 ^ k
~~~

</details>

<a id="s6-19"></a>

## §6.19 · [Chapter](chapters/expansion.en.md)

<a id="f57"></a>

**57 · Direct statement**  [`exact_even_cycle_window`](../lean/Erdos64/ExpanderEvenWindow.lean#L52)

In the [full definition](../lean/Erdos64/ExpanderExactCycles.lean#L183), 2-connectivity means order at least three, connectivity and connectivity after any vertex deletion. Degrees lie between three and $D$. Every side of at most half the order has at least $h$ times its size in outgoing edges, counted once per undirected edge. At least $\eta n$ distinct vertices lie on cycles of length at most $m_0$. The constants precede the graph and target in the quantifiers. Eventually every even length in $[C\log n,c\sqrt n]$ occurs.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.exact_even_cycle_window : ∀ {D m₀ : ℕ} {h η : ℝ},
  0 < h → 0 < η → Erdos64.ExpanderExactCycles.ExactEvenCycleWindow D h η m₀
~~~

</details>

<a id="f58"></a>

**58 · Direct statement**  [`degree_volume_conductance_iff`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L17)

[Volume](../lean/Erdos64/ExpanderVolumeGap.lean#L13) sums degrees in the original graph. Testing sets of at most half the volume is equivalent to normalizing every cut by the smaller volume. Passing from a cardinality bound to conductance requires a separate argument.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj] (h : ℝ),
  (∀ (T : Finset V),
      2 * Erdos64.ExpanderDegreeMoments.setVolume G T ≤ Erdos64.ExpanderDegreeMoments.setVolume G Finset.univ →
        h * ↑(Erdos64.ExpanderDegreeMoments.setVolume G T) ≤ ↑(Erdos64.ExpanderExactCycles.cutEdges G ↑T).ncard) ↔
    ∀ (T : Finset V),
      h * ↑(Min.min (Erdos64.ExpanderDegreeMoments.setVolume G T) (Erdos64.ExpanderDegreeMoments.setVolume G Tᶜ)) ≤
        ↑(Erdos64.ExpanderExactCycles.cutEdges G ↑T).ncard
~~~

</details>

<a id="f59"></a>

**59 · Direct statement**  [`exact_degree_even_cycle_window`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L40)

The [degree-moment theorem](../lean/Erdos64/ExpanderDegreeWindowScales.lean#L8) keeps 2-connectivity, minimum degree three and short-cycle vertex density. It assumes $0<\alpha\le1$, $\sum d^{1+\alpha}\le An$ and fixed positive volume conductance. The interval is $[C\log n,c/\lVert\pi\rVert_2]$ for the normalized degree law $\pi$, with no fixed maximum degree. Reducing higher moments, excluding counterexamples given cardinality expansion and weakening the tail conditions are separate steps.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window : ∀ {α A h η : ℝ} {m₀ : ℕ},
  0 < α → α ≤ 1 → 0 < h → 0 < η → Erdos64.ExpanderDegreeMoments.ExactDegreeEvenCycleWindow α A h η m₀
~~~

</details>

<a id="f60"></a>

**60 · Direct statement**  [`exact_even_cycle_window_of_power_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L224)

Replace expansion in entry 57 by at least $\kappa s^{1-1/d}$ outgoing edges for each set of size $1\le s\le n/2$, with $\kappa>0$ and $d>4$. The resulting interval is $[Cn^{2/d},c\sqrt n]$. Short-cycle vertex density is still required. Equality $d=4$ is excluded.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry : ∀ {D m₀ : ℕ} {κ d η : ℝ},
  0 < D →
    0 < κ →
      4 < d →
        0 < η →
          ∃ C > 0,
            ∃ c > 0,
              ∃ n₀,
                ∀ n ≥ n₀,
                  ∀ (G : SimpleGraph (Fin n)),
                    3 ≤ n →
                      G.Connected →
                        (∀ (v : Fin n), (SimpleGraph.induce {v}ᶜ G).Connected) →
                          (∀ (u : Fin n), 3 ≤ G.degree u ∧ G.degree u ≤ D) →
                            (∀ (T : Finset (Fin n)),
                                T.Nonempty →
                                  2 * T.card ≤ n →
                                    κ * ↑T.card ^ (1 - 1 / d) ≤ ↑(Erdos64.ExpanderExactCycles.cutEdges G ↑T).ncard) →
                              η * ↑n ≤ ↑{u | Erdos64.ExpanderExactCycles.RootOnShortCycle G u m₀}.ncard →
                                ∀ (P : ℕ), Even P → C * ↑n ^ (2 / d) ≤ ↑P → ↑P ≤ c * √↑n → Erdos64.HasCycleLength G P
~~~

</details>

<a id="f61"></a>

**61 · Direct statement**  [`exact_even_cycle_window_of_log_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L308)

With expansion in entry 57 replaced by at least $\kappa s/(\log(2s))^a$ outgoing edges for $\kappa>0$, $a\ge0$ and $1\le s\le n/2$, the interval becomes $[C(\log(2n))^{2a+1},c\sqrt n]$. The endpoints and quantification over targets are included.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry : ∀ {D m₀ : ℕ} {κ a η : ℝ},
  0 < D →
    0 < κ →
      0 ≤ a →
        0 < η →
          ∃ C > 0,
            ∃ c > 0,
              ∃ n₀,
                ∀ n ≥ n₀,
                  ∀ (G : SimpleGraph (Fin n)),
                    3 ≤ n →
                      G.Connected →
                        (∀ (v : Fin n), (SimpleGraph.induce {v}ᶜ G).Connected) →
                          (∀ (u : Fin n), 3 ≤ G.degree u ∧ G.degree u ≤ D) →
                            (∀ (T : Finset (Fin n)),
                                T.Nonempty →
                                  2 * T.card ≤ n →
                                    κ * ↑T.card / Real.log (2 * ↑T.card) ^ a ≤
                                      ↑(Erdos64.ExpanderExactCycles.cutEdges G ↑T).ncard) →
                              η * ↑n ≤ ↑{u | Erdos64.ExpanderExactCycles.RootOnShortCycle G u m₀}.ncard →
                                ∀ (P : ℕ),
                                  Even P →
                                    C * Real.log (2 * ↑n) ^ (2 * a + 1) ≤ ↑P → ↑P ≤ c * √↑n → Erdos64.HasCycleLength G P
~~~

</details>

<a id="f62"></a>

**62 · Direct statement**  [`eventually_hasPowerCycle_of_power_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L85)

With degrees, connectivity and [power profile](../lean/Erdos64/ExpanderProfileMixing.lean#L324) as in entry 60, sufficiently large graphs have some power cycle, without an extra density hypothesis. Under the contrary assumption [linear short-cycle packing](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L12) supplies the density. This does not remove density from the full interval theorem.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile : ∀ {D : ℕ} {κ d : ℝ},
  0 < D →
    0 < κ →
      4 < d →
        ∃ n₀,
          ∀ n ≥ n₀,
            ∀ (G : SimpleGraph (Fin n)),
              3 ≤ n →
                G.Connected →
                  (∀ (v : Fin n), (SimpleGraph.induce {v}ᶜ G).Connected) →
                    (∀ (u : Fin n), 3 ≤ G.degree u ∧ G.degree u ≤ D) →
                      Erdos64.ExpanderExactCycles.EdgeExpansionProfile G
                          (Erdos64.ExpanderExactCycles.powerExpansionProfile κ (1 / d)) →
                        Erdos64.HasPowerCycle G
~~~

</details>

<a id="f63"></a>

**63 · Direct statement**  [`eventually_hasPowerCycle_of_log_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L108)

The [logarithmic profile](../lean/Erdos64/ExpanderProfileMixing.lean#L41) in entry 61 likewise gives some power cycle. Taking $a=0$ includes constant expansion. Both corollaries retain a maximum degree bound, so a degree-moment corollary without that bound needs further work.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile : ∀ {D : ℕ} {κ a : ℝ},
  0 < D →
    0 < κ →
      0 ≤ a →
        ∃ n₀,
          ∀ n ≥ n₀,
            ∀ (G : SimpleGraph (Fin n)),
              3 ≤ n →
                G.Connected →
                  (∀ (v : Fin n), (SimpleGraph.induce {v}ᶜ G).Connected) →
                    (∀ (u : Fin n), 3 ≤ G.degree u ∧ G.degree u ≤ D) →
                      Erdos64.ExpanderExactCycles.EdgeExpansionProfile G
                          (Erdos64.ExpanderExactCycles.logExpansionProfile κ a) →
                        Erdos64.HasPowerCycle G
~~~

</details>

<a id="f64"></a>

**64 · Intermediate step**  [`exists_critical_profile_of_isoperimetry`](../lean/Erdos64/ExpanderCriticalProfile.lean#L247)

For any $b>0$, at least $\kappa s^{3/4}(\log(2s))^b$ outgoing edges yield the [shifted logarithmic profile](../lean/Erdos64/ExpanderCriticalProfile.lean#L177), allowing a smaller positive constant $\kappa'$. This reformulates the isoperimetry. Critical return probabilities and sparse cuts require further steps.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.exists_critical_profile_of_isoperimetry : ∀ {κ b : ℝ},
  0 < κ →
    0 < b →
      ∃ κ' > 0,
        ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
          (∀ (T : Finset (Fin n)),
              T.Nonempty →
                2 * T.card ≤ n →
                  κ * ↑T.card ^ (3 / 4) * Real.log (2 * ↑T.card) ^ b ≤
                    ↑(Erdos64.ExpanderExactCycles.cutEdges G ↑T).ncard) →
            Erdos64.ExpanderExactCycles.EdgeExpansionProfile G
              (Erdos64.ExpanderExactCycles.criticalExpansionProfile κ' b)
~~~

</details>

<a id="f65"></a>

**65 · Intermediate step**  [`critical_profile_dyadic_dissipation`](../lean/Erdos64/ExpanderCriticalProfile.lean#L304)

For a graph with the degree cap and this profile, take a probability vector $f$ and $U=\sum f^2$. Require $U>16/n$ and $2^{-j-1}<U\le2^{-j}$. One lazy step decreases the sum of squares by at least the [specified amount](../lean/Erdos64/ExpanderCriticalProfile.lean#L289). The time tail for $b>1/4$, the interval and the linear packing of sparse sets still use written arguments.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.ExpanderExactCycles.critical_profile_dyadic_dissipation : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] [Nonempty V] (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj] {κ b : ℝ},
  0 < κ →
    0 < b →
      ∀ {D : ℕ},
        0 < D →
          (∀ (u : V), G.degree u ≤ D) →
            Erdos64.ExpanderExactCycles.EdgeExpansionProfile G
                (Erdos64.ExpanderExactCycles.criticalExpansionProfile κ b) →
              ∀ (f : V → ℝ),
                (∀ (u : V), 0 ≤ f u) →
                  ∑ u, f u = 1 →
                    ∀ (j : ℕ),
                      have U := ∑ u, f u ^ 2;
                      16 / ↑(Fintype.card V) < U →
                        (1 / 2) ^ (j + 1) < U →
                          U ≤ (1 / 2) ^ j →
                            Erdos64.ExpanderExactCycles.criticalDissipation κ b D j ≤
                              U - ∑ u, (Erdos64.ExpanderExactCycles.lazyKernel G D).mulVec f u ^ 2
~~~

</details>

<a id="s6-20"></a>

## §6.20 · [Chapter](chapters/expansion.en.md)

<a id="f66"></a>

**66 · Intermediate step**  [`facial_triangle_of_cubic_corner`](../lean/Erdos64/CurveTriangleJordan.lean#L1486)

A [charted embedding](../lean/Erdos64/CurvePlaneEmbedding.lean#L284) has oriented local data straightening the initial edge arcs. For a triangle $xpq$ with $d(p)=3$ and connectivity after deleting $x,q$, the conclusion is a [consistent successor relation at the three corners](../lean/Erdos64/PlanarSixHub.lean#L56). Obtaining this data from abstract planarity and establishing the required connectivity are separate steps.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.facial_triangle_of_cubic_corner : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : (v : V) → Fintype ↑(G.neighborSet v)] (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) {x p q : V}
  (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q),
  G.degree p = 3 → (SimpleGraph.induce {x, q}ᶜ G).Connected → Erdos64.PlanarSixHub.FacialTriangle D.rotation xp xq pq
~~~

</details>

<a id="f67"></a>

**67 · Direct statement**  [`consecutive_spoke_deletion_cofacial`](../lean/Erdos64/PlanarSixHubDeletion.lean#L287)

In a finite charted drawing, delete [three consecutive spokes](../lean/Erdos64/PlanarSixHubDeletion.lean#L183) starting at any neighbor of a degree-six vertex in the rotation. The three outer endpoints lie on the frontier of one complementary component. Cofaciality alone needs neither short-cycle exclusions nor degree constraints elsewhere.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_deletion_cofacial : ∀ {V : Type u_1}
  [inst : DecidableEq V] [inst_1 : Fintype V] {G : SimpleGraph V} [inst_2 : DecidableRel G.Adj]
  (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) (x : V) (p : ↑(G.neighborSet x)),
  G.degree x = 6 →
    have ports := D.consecutiveSpokePorts x p;
    have H := Erdos64.PlanarSixHub.deleteSpokes G x ports;
    have E := D.restrictEdges ⋯;
    ∃ z ∉ E.trace, ∀ v ∈ ports, E.point v ∈ frontier (connectedComponentIn E.traceᶜ z)
~~~

</details>

<a id="f68"></a>

**68 · Direct statement**  [`partner_deletion_cofacial`](../lean/Erdos64/PlanarPartnerDeletion.lean#L216)

Let $p,q$ be consecutive at a degree-six vertex $x$, with $k$ immediately before or after the pair. After deleting $p,q$ and $xk$, a surviving neighbor $u$ of $p$, a surviving neighbor $v$ of $q$ and $k$ are cofacial. Distinctness, degrees and independence use separate hypotheses on the partner edge and short cycles.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_cofacial : ∀ {V : Type u_1} [inst : DecidableEq V]
  [inst_1 : Fintype V] {G : SimpleGraph V} [inst_2 : DecidableRel G.Adj]
  (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) (x : V),
  G.degree x = 6 →
    ∀ {p q k : ↑(G.neighborSet x)},
      (D.rotation x) p = q →
        k = (Equiv.symm (D.rotation x)) p ∨ k = (D.rotation x) q →
          ∀ {u v : ↑(Erdos64.PlanarSixHub.partnerSurvivors ↑p ↑q)},
            G.Adj ↑p ↑u →
              G.Adj ↑q ↑v →
                have E := (D.restrictEdges ⋯).induce (Erdos64.PlanarSixHub.partnerSurvivors ↑p ↑q);
                ∃ z ∉ E.trace,
                  have F := connectedComponentIn E.traceᶜ z;
                  E.point u ∈ frontier F ∧ E.point v ∈ frontier F ∧ D.point ↑k ∈ frontier F
~~~

</details>

<a id="f69"></a>

**69 · Intermediate step**  [`consecutive_spoke_distance_bounds`](../lean/Erdos64/PlanarPortDistances.lean#L254)

The [cofacial three-port threshold theorem](../lean/Erdos64/PlanarPortDistances.lean#L226) is an **explicit input**. If all other vertices are cubic and cycles of lengths $4,8,16,32$ are absent, the maximum port distance after deletion in entry 67 is at most seven, or six for independent ports. Distances initially allow infinity. This declaration depends on the threshold theorem.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_distance_bounds : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] {G : SimpleGraph V} [inst_2 : DecidableRel G.Adj],
  Erdos64.PlanarSixHub.CofacialPortThresholdTheorem →
    ∀ (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) (x : V) (p : ↑(G.neighborSet x)),
      G.degree x = 6 →
        (∀ (w : V), w ≠ x → G.degree w = 3) →
          ¬Erdos64.PlanarSixHub.HasSixHubShortCycle G →
            have q := (D.rotation x) p;
            have r := (D.rotation x) q;
            have H := Erdos64.PlanarSixHub.deleteSpokes G x (D.consecutiveSpokePorts x p);
            (Erdos64.PlanarSixHub.sortedPortDistances H ↑p ↑q ↑r).2.2 ≤ 7 ∧
              (¬H.Adj ↑p ↑q →
                ¬H.Adj ↑p ↑r → ¬H.Adj ↑q ↑r → (Erdos64.PlanarSixHub.sortedPortDistances H ↑p ↑q ↑r).2.2 ≤ 6)
~~~

</details>

<a id="f70"></a>

**70 · Intermediate step**  [`partner_deletion_distance_bound`](../lean/Erdos64/PlanarPortDistances.lean#L283)

Under the hypotheses of entry 69, also require $p,q$ in entry 68 to be adjacent. The two exterior neighbors, distinct from and nonadjacent to $x$, together with $k$ give three distinct ports of maximum distance at most six. Exhaustion of extendible neighborhoods is a further step.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_distance_bound : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] {G : SimpleGraph V} [inst_2 : DecidableRel G.Adj],
  Erdos64.PlanarSixHub.CofacialPortThresholdTheorem →
    ∀ (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) (x : V),
      G.degree x = 6 →
        (∀ (w : V), w ≠ x → G.degree w = 3) →
          ¬Erdos64.PlanarSixHub.HasSixHubShortCycle G →
            ∀ {p q k : ↑(G.neighborSet x)},
              G.Adj ↑p ↑q →
                (D.rotation x) p = q →
                  k = (Equiv.symm (D.rotation x)) p ∨ k = (D.rotation x) q →
                    have H := Erdos64.PlanarSixHub.partnerDeletion G x ↑p ↑q ↑k;
                    ∃ a b c,
                      (G.Adj ↑p ↑a ∧ ↑a ≠ x ∧ ¬G.Adj x ↑a) ∧
                        (G.Adj ↑q ↑b ∧ ↑b ≠ x ∧ ¬G.Adj x ↑b) ∧
                          ↑c = ↑k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (Erdos64.PlanarSixHub.sortedPortDistances H a b c).2.2 ≤ 6
~~~

</details>

<a id="f71"></a>

**71 · Finite check**  [`baseArcs_return_lower_bound`](../lean/Erdos64/PlanarPortCertificate.lean#L347)

For each of four tables and 720 starts, take a first edge and a [nonbacktracking first return to the root](../lean/Erdos64/PlanarPortCertificate.lean#L136). The doubled weight including the first edge is at least 66. Rotation reduces the starts to 144 checked by [kernel evaluation](../lean/Erdos64/PlanarPortCertificate.lean#L320). Neighborhood enumeration at a six-valent vertex is a different check.

<details><summary>Show Lean type</summary>

~~~text
Erdos64.PlanarSixHub.PortCertificate.baseArcs_return_lower_bound : ∀ (r : Fin 4) {root first weight steps cost : ℕ},
  root < 720 →
    (first, weight) ∈ Erdos64.PlanarSixHub.PortCertificate.baseArcs r root →
      Erdos64.PlanarSixHub.PortCertificate.ReturnRoute (Erdos64.PlanarSixHub.PortCertificate.baseArcs r) root root first
          steps cost →
        66 ≤ weight + cost
~~~

</details>

<a id="f72"></a>

**72 · Intermediate step**  [`shortCycle_of_splice`](../lean/Erdos64/PlanarPortSplice.lean#L221)

Given [wiring with local turn inequalities](../lean/Erdos64/PlanarPortSplice.lean#L15), if the splice has a cycle of length $4,8,16$ or $32$, the original piece has one too. The implication runs from the splice back to the piece. Existence of such a cycle in the splice needs additional input.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.PortCertificate.Wiring.shortCycle_of_splice : ∀ {V : Type u_1} {G : SimpleGraph V} {r : Fin 4}
  (W : Erdos64.PlanarSixHub.PortCertificate.Wiring G r),
  Erdos64.PlanarSixHub.HasSixHubShortCycle W.splice → Erdos64.PlanarSixHub.HasSixHubShortCycle G
~~~

</details>

<a id="f73"></a>

**73 · Intermediate step**  [`exists_cubic_of_threshold`](../lean/Erdos64/PlanarPortSplice.lean#L508)

There are exactly three distinct bivalent ports, all other vertices cubic. If the three sorted distances dominate [one of four thresholds](../lean/Erdos64/PlanarPortDistances.lean#L126) coordinatewise, a cubic splice exists in which every cycle using a wire has length at least 33. No plane embedding is part of the conclusion. Proving planarity is still necessary before invoking the external planar cubic theorem.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.PortCertificate.Wiring.exists_cubic_of_threshold : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : DecidableRel G.Adj] {a b c : V},
  a ≠ b →
    a ≠ c →
      b ≠ c →
        (∀ (x : V), G.degree x = if x = a ∨ x = b ∨ x = c then 2 else 3) →
          Erdos64.PlanarSixHub.DominatesPortThreshold (Erdos64.PlanarSixHub.sortedPortDistances G a b c) →
            ∃ row ports,
              (∀ (i : Erdos64.PlanarSixHub.PortCertificate.BaseVertex), Set.range ⇑(ports i) = {a, b, c}) ∧
                ∃ (distance :
                  ∀ (i : Erdos64.PlanarSixHub.PortCertificate.BaseVertex) (s t : Fin 3),
                    s ≠ t →
                      ↑(Erdos64.PlanarSixHub.PortCertificate.slotWeight
                            (Erdos64.PlanarSixHub.PortCertificate.localTurns row ↑i) (3 - ↑s - ↑t)) ≤
                        G.edist ((ports i) s) ((ports i) t) + 1),
                  have W := Erdos64.PlanarSixHub.PortCertificate.Wiring.ofSlots (fun i s => (ports i) s) distance;
                  W.splice.IsRegularOfDegree 3 ∧
                    ∀ {v : Erdos64.PlanarSixHub.PortCertificate.BaseVertex × V} (p : W.splice.Walk v v),
                      p.IsCycle → (∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) → 33 ≤ p.length
~~~

</details>

<a id="f74"></a>

**74 · Intermediate step**  [`mem_component_of_nonseparating_union`](../lean/Erdos64/PlanarWinding.lean#L435)

For closed $S,K$ in the complex plane with preconnected intersection, let $a,b$ be in the same component of each complement. The theorem assumes the component of $a$ in the complement of the union is bounded and places $b$ in that component. This topological lemma alone does not prove planarity of the splice.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.mem_component_of_nonseparating_union : ∀ {S K : Set ℂ},
  IsClosed S →
    IsClosed K →
      IsPreconnected (S ∩ K) →
        ∀ {a b : ℂ},
          b ∈ connectedComponentIn Sᶜ a →
            b ∈ connectedComponentIn Kᶜ a →
              Bornology.IsBounded (connectedComponentIn (S ∪ K)ᶜ a) → b ∈ connectedComponentIn (S ∪ K)ᶜ a
~~~

</details>

<a id="f75"></a>

**75 · Direct statement**  [`exists_injective_path_subset`](../lean/Erdos64/PathArc.lean#L375)

In any metric space, the image of a continuous path between distinct endpoints contains the image of an injective path with the same endpoints. This only asserts containment. The original path need not be injective or have just finitely many loops to remove.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.exists_injective_path_subset : ∀ {X : Type u_1} [inst : MetricSpace X] {a b : X} (p : Path a b),
  a ≠ b → ∃ arc, Function.Injective ⇑arc ∧ Set.range ⇑arc ⊆ Set.range ⇑p
~~~

</details>

<a id="f76"></a>

**76 · Direct statement**  [`exists_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L947)

In a [curve embedding](../lean/Erdos64/CurvePlaneEmbedding.lean#L13) of a finite graph, a bivalent vertex on the frontier of a complementary component has an injective access arc from that vertex, lying in the component for parameters in $(0,1]$. The oriented charts of entry 66 are unnecessary here.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_face_access : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : Fintype V] [inst_1 : DecidableRel G.Adj] (E : Erdos64.PlanarSixHub.CurveEmbedding G) {x : V},
  G.degree x = 2 →
    ∀ {z : ℝ × ℝ},
      E.point x ∈ frontier (connectedComponentIn E.traceᶜ z) →
        ∃ arc,
          ContinuousOn arc (Set.Icc 0 1) ∧
            Set.InjOn arc (Set.Icc 0 1) ∧ arc 0 = E.point x ∧ arc '' Set.Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z
~~~

</details>

<a id="f77"></a>

**77 · Direct statement**  [`exists_disjoint_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L995)

For a finite family of distinct bivalent ports on the frontier of a single complementary component, the arcs can be chosen simultaneously with pairwise disjoint images including both endpoints. The other vertices need not be cubic.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.CurveEmbedding.exists_disjoint_bivalent_face_access : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : Fintype V] [inst_1 : DecidableRel G.Adj] (E : Erdos64.PlanarSixHub.CurveEmbedding G) {ι : Type u_2} [Finite ι]
  (port : ι ↪ V),
  (∀ (i : ι), G.degree (port i) = 2) →
    ∀ {z : ℝ × ℝ},
      (∀ (i : ι), E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) →
        ∃ arc,
          (∀ (i : ι),
              ContinuousOn (arc i) (Set.Icc 0 1) ∧
                Set.InjOn (arc i) (Set.Icc 0 1) ∧
                  arc i 0 = E.point (port i) ∧ arc i '' Set.Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z) ∧
            Pairwise fun i j => Disjoint (arc i '' Set.Icc 0 1) (arc j '' Set.Icc 0 1)
~~~

</details>

<a id="f78"></a>

**78 · Direct statement**  [`exists_outer_face_with_bivalent_access`](../lean/Erdos64/PlanarOuterFace.lean#L275)

Start with a point off the drawing and the specified ports on the boundary of its face. There is a new embedding of the same graph with disjoint access from these ports to a face containing the exterior of a sufficiently large disk. The embedding may change.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.CurveEmbedding.exists_outer_face_with_bivalent_access : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : Fintype V] [inst_1 : DecidableRel G.Adj] (E : Erdos64.PlanarSixHub.CurveEmbedding G) {ι : Type u_2} [Finite ι]
  (port : ι ↪ V),
  (∀ (i : ι), G.degree (port i) = 2) →
    ∀ {z : ℝ × ℝ},
      z ∉ E.trace →
        (∀ (i : ι), E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) →
          ∃ D w R out,
            w ∉ D.trace ∧
              0 < R ∧
                (∀ (p : ℝ × ℝ), R < ‖Complex.equivRealProdCLM.symm p‖ → p ∈ connectedComponentIn D.traceᶜ w) ∧
                  (∀ (i : ι),
                      ContinuousOn (out i) (Set.Icc 0 1) ∧
                        Set.InjOn (out i) (Set.Icc 0 1) ∧
                          out i 0 = D.point (port i) ∧ out i '' Set.Ioc 0 1 ⊆ connectedComponentIn D.traceᶜ w) ∧
                    Pairwise fun i j => Disjoint (out i '' Set.Icc 0 1) (out j '' Set.Icc 0 1)
~~~

</details>

<a id="f79"></a>

**79 · Direct statement**  [`exists_bivalent_circle_access`](../lean/Erdos64/PlanarPortRouting.lean#L421)

The whole trace can be placed strictly inside a disk, with pairwise disjoint simple arcs from the ports meeting the circle only at their final endpoints. Neither the endpoints nor their circular order are prescribed. A planar splice along the base, the planar cubic theorem and final neighborhood enumeration remain additional steps toward the full six-valent result.

<details><summary>Show Lean type</summary>

~~~text
@Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_circle_access : ∀ {V : Type u_1} [inst : Fintype V]
  {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj] (E : Erdos64.PlanarSixHub.CurveEmbedding G) {ι : Type u_2}
  [Finite ι] (port : ι ↪ V),
  (∀ (i : ι), G.degree (port i) = 2) →
    ∀ {z : ℝ × ℝ},
      z ∉ E.trace →
        (∀ (i : ι), E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) →
          ∃ D w r out,
            w ∉ D.trace ∧
              0 < r ∧
                (∀ p ∈ D.trace, ‖Complex.equivRealProdCLM.symm p‖ < r) ∧
                  (∀ (i : ι),
                      Continuous (out i) ∧
                        Set.InjOn (out i) (Set.Icc 0 1) ∧
                          out i 0 = D.point (port i) ∧
                            out i '' Set.Ioc 0 1 ⊆ connectedComponentIn D.traceᶜ w ∧
                              ‖Complex.equivRealProdCLM.symm (out i 1)‖ = r ∧
                                ∀ t ∈ Set.Ico 0 1, ‖Complex.equivRealProdCLM.symm (out i t)‖ < r) ∧
                    Pairwise fun i j => Disjoint (out i '' Set.Icc 0 1) (out j '' Set.Icc 0 1)
~~~

</details>
