# 正文命题与 Lean 声明逐项核对

[English](fidelity.en.md) · [分节目录](index.zh.md) · [范围总表](lean.zh.md) · [逐项公理](declarations.zh.md) · [声明类型复核](../lean/checks/Statements.lean)

**核对对象为 79 条代表性声明及其对应的书面命题。** 点击声明名查看源码。展开下方的类型可见 Lean 4.24.0 执行 `#check @声明名` 的输出。Lean 打印类型时可能略去能推知的参数类型、证明项和局部记号，完整量词、定义与上下文以链接源码为准。各项公理及原生计算依赖见[公理表](declarations.zh.md)。

“对应结论”仅指本条文字所说的结论。“有限核验”指程序结果或有限对象的检查，是否使用原生计算另列。“中间步骤”说明还需要哪些输入或推导。一个章节可以三者兼有。这里检查命题的对应关系，没有声称人工逐行复审全部书面证明或形式化了所有后续推论。

公用定义中，[幂长圈](../lean/Erdos64/Stage.lean#L12)是一个长度恰为 $2^k$、$k\ge2$ 的简单圈，允许有弦。[全局最小阶反例](../lean/Erdos64/BipartiteCore.lean#L235)非空、最小度至少三、无幂长圈，所有更小的同类最小度图均须有幂长圈。未额外最小化边数。

[§1](#s1) · [§2](#s2) · [§3](#s3) · [§4](#s4) · [§4.5](#s4-5) · [§4.6](#s4-6) · [§4.8](#s4-8) · [§5](#s5) · [§6.8](#s6-8) · [§6.9](#s6-9) · [§6.10](#s6-10) · [§6.11](#s6-11) · [§6.12](#s6-12) · [§6.13](#s6-13) · [§6.14](#s6-14) · [§6.15](#s6-15) · [§6.16](#s6-16) · [§6.17](#s6-17) · [§6.18](#s6-18) · [§6.19](#s6-19) · [§6.20](#s6-20)

<a id="s1"></a>

## §1 · [正文](chapters/short-cycles.zh.md)

<a id="f01"></a>

**01 · 中间步骤**  [`hasPowerCycle_of_even_cycle_interval`](../lean/Erdos64/Stage.lean#L108)

正文从半围长路径覆盖条件构造圈。这里输入图含圈以及 $[g,2g-2]$ 内每个偶数均为圈长，输出一个幂长圈。由覆盖条件得到整段长度和奇围长的分支仍须另证。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.hasPowerCycle_of_even_cycle_interval : ∀ {V : Type u_1} {G : SimpleGraph V},
  ¬G.IsAcyclic →
    (∀ (n : ℕ), G.girth ≤ n → n ≤ 2 * G.girth - 2 → Even n → Erdos64.HasCycleLength G n) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f02"></a>

**02 · 中间步骤**  [`hasCycleLength_append_complements`](../lean/Erdos64/Stage.lean#L137)

输入两条反向同端简单路，长度均为 $g-t$，有正长度、边不交和尾部顶点不交条件。输出简单圈长 $2g-2t$。从两条最短圈的相交方式取得这些互补弧仍属前置步骤。

<details><summary>查看 Lean 类型</summary>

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

## §2 · [正文](chapters/short-cycles.zh.md)

<a id="f03"></a>

**03 · 有限核验**  [`short_returns`](../lean/Erdos64/PentagonReturns.lean#L49)

定理 2 的不交五圈分支。按三种相位和编码的短回返枚举，前两相位无余项，第三相位只余 $((3,1),(3,1))$。将任意图约到这些输入及最后的八圈改道用书面证明。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.PentagonReturns.short_returns : Erdos64.PentagonReturns.survivors 0 = [] ∧
  Erdos64.PentagonReturns.survivors 1 = [] ∧ Erdos64.PentagonReturns.survivors 2 = [((3, 1), 3, 1)]
~~~

</details>

<a id="f04"></a>

**04 · 有限核验**  [`no_joint_short_failure`](../lean/Erdos64/PentagonClusters.lean#L154)

定理 2 的相交五圈分支。在长度 2 至 6 的部件字和四种起始相位上，三种闭合不会同时失败。部件分类、长回返与未覆盖点的处理不随此布尔等式得到。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.PentagonClusters.no_joint_short_failure : ((List.range 5).all fun n =>
    (Erdos64.PentagonClusters.words✝ (n + 2)).all fun bs =>
      (List.range 4).all fun phase =>
        !Erdos64.PentagonClusters.hasJointFailure✝ (Erdos64.PentagonClusters.rows✝ phase bs)) =
  Bool.true
~~~

</details>

<a id="s3"></a>

## §3 · [正文](chapters/short-cycles.zh.md)

<a id="f05"></a>

**05 · 有限核验**  [`triangle_search`](../lean/Erdos64/TriangleHexagons.lean#L76)

对应定理 3.2 的三角形分支。[搜索条件](../lean/Erdos64/TriangleHexagons.lean#L49)会为邻近边补足两个六圈，检查从一个三角形起步、预算 256 时以 50 个已访问状态清空队列。定理 3.6 只要求一重覆盖，另用[根三角形分类](notes/rooted-triangle-hexagon-cores.zh.md)和[全图证明](notes/cubic-hexagon-edge-cover.zh.md)。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.TriangleHexagons.triangle_search : Erdos64.TriangleHexagons.explore✝ 256 [#[[1, 2], [0, 2], [0, 1]]] [] =
  Option.some 50
~~~

</details>

<a id="f06"></a>

**06 · 有限核验**  [`configuration_counts`](../lean/Erdos64/MixedGluing.lean#L107)

定理 3.4。此声明计数 10,912 个短平衡输入和 128 个四块输入。[路线存在性](../lean/Erdos64/MixedGluing.lean#L91)另证长度 3 至 7 的平衡字及四块双弦情形。把字和端位解释为宿主图中的简单圈、处理长圈及取得平衡圈另需论证。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.MixedGluing.configuration_counts : have count := fun n =>
  (List.flatMap (fun w => List.filter (Erdos64.MixedGluing.balanced w) (List.range (2 ^ n)))
      (Erdos64.MixedGluing.words n)).length;
(List.map (fun n => count (n + 3)) (List.range 5)).sum = 10912 ∧ count 4 = 128
~~~

</details>

<a id="s4"></a>

## §4 · [正文](chapters/girth.zh.md)

<a id="f07"></a>

**07 · 对应结论**  [`theorem_four`](../lean/Erdos64/TheoremFour.lean#L10)

[展开定义](../lean/Erdos64/HighEvenGirth.lean#L16)可见 $n\ge2^{2^{400}}$、最小度至少三，排除所有 $t\le10^6\log_2\log_2 n$ 的偶长简单圈。允许短奇圈，输入无最大度或正则性假设。结论回到原图。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.HighEvenGirth.theorem_four : Erdos64.HighEvenGirth.ExplicitStatement
~~~

</details>

<a id="f08"></a>

**08 · 对应结论**  [`theorem_four_asymptotic`](../lean/Erdos64/TheoremFour.lean#L37)

由上一条用同一显式界给出存在阶数门槛的版本。两条声明描述同一结果的定量版与渐近版。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.HighEvenGirth.theorem_four_asymptotic : Erdos64.HighEvenGirth.Statement
~~~

</details>

<a id="s4-5"></a>

## §4.5 · [正文](chapters/girth.zh.md)

<a id="f09"></a>

**09 · 对应结论**  [`exists_power_free_density`](../lean/Erdos64/FixedGirthConclusion.lean#L9)

存在绝对 $D$，使任何无幂长圈有限简单图有至多 $D n$ 条边。[密度定义](../lean/Erdos64/FixedGirthGeneral.lean#L12)在此处由移植的 Liu–Montgomery 结果推出，不作为最终围长定理的外加前提。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.FixedOrdinaryGirth.exists_power_free_density : ∃ D, Erdos64.FixedOrdinaryGirth.PowerFreeDensity D
~~~

</details>

<a id="f10"></a>

**10 · 对应结论**  [`fixed_girth_general`](../lean/Erdos64/FixedGirthConclusion.lean#L24)

先取绝对常数 $g$，再任取非空有限简单图，假设普通围长至少 $g$、最小度至少三。结论是原图有幂长简单圈。这里的围长包括奇圈，不能用来独自证明 §4.6 的固定偶围长版本。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.FixedOrdinaryGirth.fixed_girth_general : ∃ g,
  ∀ {V : Type u_1} [inst : Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj],
    g ≤ G.girth → (∀ (v : V), 3 ≤ G.degree v) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f11"></a>

**11 · 对应结论**  [`linear_short_cycle_packing`](../lean/Erdos64/FixedGirthConclusion.lean#L31)

$L,c>0$ 可以与图无关。输入是最小度至少三且无幂长圈的图，输出至少 $cn$ 个两两不交的[实际短圈点集](../lean/Erdos64/FixedGirthPacking.lean#L10)。[逐圈表述](../lean/checks/section45/Paper45.lean#L56)还给出任意奇圈横截集下的偶圈计数。此处没有要求所有圈本来就是偶圈。

<details><summary>查看 Lean 类型</summary>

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

### §4.5 的精确长度窗口另需什么

1. [原图结论](../lean/checks/section45/Paper45.lean#L56)在最小度至少三时输出固定普通围长定理及线性多个点不交短圈。它没有把指定长度当作参数。
2. [扩张分支](../lean/checks/section45/Paper45.lean#L107)假定相应的围长、阶数、度数范围、两种扩张、小规模删点后的短圈与圈上标记条件，得到某个幂长圈。它没有给出指定中心附近的全部四倍数圈长。
3. [链的中点估计](../lean/checks/section45/Paper45.lean#L161)从一条已完成的链出发。[窗口结论](../lean/checks/section45/Paper45.lean#L178)从已组装的环段出发，要求占用点集两两不交、首尾相接且闭合。设 $A$ 是基准长之和，$B$ 是容量之和，还要 $4\mid A$、$\lvert A+2B-P\rvert\le e$ 和 $r+e\le2B$，才得到 $[P-r,P+r]$ 内每个不小于三的四倍数圈长。这里 $P$ 无须是二次幂。

从扩张分支的图条件出发，对正文的目标取得满足上述全部约束的环段，仍需书面推导。这与第 10、11 条的完整结论相容。§6.19 的偶长区间采用另一组图假设。

<a id="s4-6"></a>

## §4.6 · [正文](chapters/girth.zh.md)

<a id="f12"></a>

**12 · 中间步骤**  [`exists_even_cycle`](../lean/Erdos64/ShortTheta.lean#L56)

给定三条同端、边不交且只交于端点的简单路，选出支撑在其中、长度不超过三路总长的简单偶圈。找出大量这样的 theta 及两条外接边均在声明之外。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.Theta.exists_even_cycle : ∀ {V : Type u_1} {G : SimpleGraph V} (T : Erdos64.Theta G),
  ∃ v C, C.IsCycle ∧ Even C.length ∧ C.length ≤ T.size ∧ ∀ w ∈ C.support, w ∈ T.vertices
~~~

</details>

<a id="f13"></a>

**13 · 中间步骤**  [`pack_short_thetas_of_transversal_bound`](../lean/Erdos64/ShortTheta.lean#L178)

输入是每个命中大小至多 $M$ 的所有 theta 的点集都有多于 $k$ 个点。输出点不交族 $P$，满足 $(M-1)\lvert P\rvert>k$。关键的线性命中下界本身没有在这个引理内证明。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.pack_short_thetas_of_transversal_bound : ∀ {V : Type u_1} {G : SimpleGraph V} [Fintype V] (M k : ℕ),
  (∀ (X : Finset V), (∀ (s : Finset V), Erdos64.ShortThetaSupport G M s → ∃ v ∈ s, v ∈ X) → k < X.card) →
    ∃ P, (∀ s ∈ P, Erdos64.ShortThetaSupport G M s) ∧ (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ k < (M - 1) * P.card
~~~

</details>

<a id="f14"></a>

**14 · 中间步骤**  [`even_cycle_packing_of_thetas`](../lean/Erdos64/ShortTheta.lean#L191)

输入已经点不交的短 theta 族，输出同样多、同一上界内的点不交偶圈。与前两条合用仍需短 theta 命中下界。

<details><summary>查看 Lean 类型</summary>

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

**15 · 中间步骤**  [`exists_bounded_theta_split`](../lean/Erdos64/ThetaSplitObstructions.lean#L118)

在原图无大小至多 $2L-1$ 的 theta、标点二度且给定短标点路禁长条件时，构造最大度至多六的分裂图，保持相应计数与尺度 $L$ 的禁路、禁 theta 条件。它不直接在原图给出短 theta 打包。

<details><summary>查看 Lean 类型</summary>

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

**16 · 中间步骤**  [`measurableSet_random_cactus_forest_adj`](../lean/Erdos64/ThetaRandomForest.lean#L109)

在图、标记和随机标签的可测性假设下，删去选中边后每一对点相邻的事件可测。这没有给出所需的概率估计或最终横截集界。

<details><summary>查看 Lean 类型</summary>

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

## §4.8 · [正文](chapters/girth.zh.md)

<a id="f17"></a>

**17 · 中间步骤**  [`apex_cycle_of_leaf_block`](../lean/Erdos64/ApexLeafBlock.lean#L152)

叶块有至少三点，指定根边、块内点的宿主度下界、除附着点外的邻接闭合条件，并输入符合表示条件的串并联分解。结论是四圈或八圈。由删一点后树宽至多二取得全部这些输入的步骤仍见[书面证明](notes/apex-partial-two-tree.zh.md)。

<details><summary>查看 Lean 类型</summary>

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

## §5 · [正文](chapters/constructions.zh.md)

<a id="f18"></a>

**18 · 对应结论**  [`isRegularOfDegree_three`](../lean/Erdos64/Witness370.lean#L20)

从指定边表在 `Fin 370` 上定义简单图，证明每个点的度等于三。该声明用原生计算。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.Witness370.isRegularOfDegree_three : Erdos64.Witness370.graph.IsRegularOfDegree 3
~~~

</details>

<a id="f19"></a>

**19 · 对应结论**  [`hasCycleLength64`](../lean/Erdos64/Witness370.lean#L41)

核验指定的 64 步闭走确为简单圈。存在性不排除更短的圈，$4,8,16,32$ 四项排除还需其余证据。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.Witness370.hasCycleLength64 : Erdos64.HasCycleLength Erdos64.Witness370.graph 64
~~~

</details>

<a id="f20"></a>

**20 · 有限核验**  [`base_census`](../lean/Erdos64/SpliceCertificate.lean#L142)

8,862 点构造。610 点底图及标签通过指定检查，21 步截断枚举返回 $(101634,65)$，指定底圈可展开到 128。另验不同端口的局部贡献至少三。从底图枚举到原图排除所有相应长度还要用投影证明。

<details><summary>查看 Lean 类型</summary>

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

**21 · 有限核验**  [`base_census_9076`](../lean/Erdos64/SpliceCertificate.lean#L157)

9,076 点构造。620 点底图的同类枚举返回 $(100037,65)$，并检查指定展开到 128。没有逐一陈述展开图上全部简单圈的量词，仍需同一投影论证。

<details><summary>查看 Lean 类型</summary>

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

**22 · 有限核验**  [`base_census_370`](../lean/Erdos64/SpliceCertificate.lean#L194)

370 点构造。底图截断参数为 10，返回 $(162,33)$，展开边表与所附边表相符。此计数不涉及其他底图上部件选择的最优性。

<details><summary>查看 Lean 类型</summary>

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

**23 · 有限核验**  [`block_checks`](../lean/Erdos64/SpliceCertificate.lean#L207)

两个指定部件的内部禁长检查均返回假，即程序没有找到内部 $4,8,16,32,64$ 圈。仍须把程序的枚举解释为无遗漏，并处理跨部件圈。[独立程序及数据](computations.zh.md)另外列出。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.SpliceCertificate.block_checks : Erdos64.SpliceCertificate.hasForbiddenInternalCycle✝ Bool.false = Bool.false ∧
  Erdos64.SpliceCertificate.hasForbiddenInternalCycle✝¹ Bool.true = Bool.false
~~~

</details>

<a id="s6-8"></a>

## §6.8 · [正文](chapters/reductions.zh.md)

<a id="f24"></a>

**24 · 对应结论**  [`bipartite_powerCycle_or_smaller_graph`](../lean/Erdos64/BipartiteCore.lean#L167)

二部图须含圈，度低于三的点总数至多三，包括孤点和叶。结论是原图有幂长圈，或存在严格更小、非空且最小度至少三的无幂长圈简单图。较小的图不要求二部。

<details><summary>查看 Lean 类型</summary>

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

**25 · 对应结论**  [`independent_ncard_lt_neighborhood`](../lean/Erdos64/BipartiteCore.lean#L255)

在[全局最小阶反例](../lean/Erdos64/BipartiteCore.lean#L235)中，每个非空独立集的邻域严格更大。最小性对全部反例取，未限于三正则反例。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.ShortCycleReductions.independent_ncard_lt_neighborhood : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {I : Set V}, G.IsIndepSet I → I.Nonempty → I.ncard < (⋃ v ∈ I, G.neighborSet v).ncard
~~~

</details>

<a id="f26"></a>

**26 · 对应结论**  [`odd_cycle_after_deleting_edge`](../lean/Erdos64/BipartiteCore.lean#L411)

任给一对点，删这条无向边后有奇长简单圈。包含任删一边的情形。删去三角形全部边或全部顶点的推广另需论证。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.ShortCycleReductions.odd_cycle_after_deleting_edge : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ (u v : V), ∃ n, Odd n ∧ Erdos64.HasCycleLength (G.deleteEdges {s(u, v)}) n
~~~

</details>

<a id="s6-9"></a>

## §6.9 · [正文](chapters/separators.zh.md)

<a id="f27"></a>

**27 · 对应结论**  [`equal_shores_of_vertex_deletion`](../lean/Erdos64/BipartiteCore.lean#L318)

已给出删去 $x$ 后两个非空、不交且覆盖剩余顶点的独立集，推出两侧等大且原图阶为奇数。此处不推导存在这样的 $x$。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.ShortCycleReductions.equal_shores_of_vertex_deletion : ∀ {V : Type u_1} (G : SimpleGraph V) [Fintype V],
  Erdos64.ShortCycleReductions.IsOrderMinimalCounterexample G →
    ∀ {x : V} {U W : Set V},
      G.IsIndepSet U →
        G.IsIndepSet W → U.Nonempty → W.Nonempty → Disjoint U W → U ∪ W = {x}ᶜ → U.ncard = W.ncard ∧ Odd (Nat.card V)
~~~

</details>

<a id="f28"></a>

**28 · 对应结论**  [`four_cubic_neighbors_of_vertex_deletion`](../lean/Erdos64/VertexDeletion.lean#L123)

在给定的删点二分下，$x$ 每侧各至少有四个在原图度恰为三的邻点。与上一条合用仍不能替代正文中用符号图分解得到的奇圈二择一。

<details><summary>查看 Lean 类型</summary>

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

**29 · 对应结论**  [`odd_cycle_lengths_of_bipartite_vertex_deletion`](../lean/Erdos64/SplitOddCycles.lean#L151)

在同一删点假设下，两条奇长简单圈都以 $x$ 为起终点，仅在 $x$ 相交，总长为 $2^k$。声明不含正文中任避一个指定三度点、指定两条边、总长上界等加强。

<details><summary>查看 Lean 类型</summary>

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

## §6.10 · [正文](chapters/separators.zh.md)

<a id="f30"></a>

**30 · 对应结论**  [`dyadic_paths_in_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L296)

若 $R=N(I)$ 比独立集 $I$ 多一点，则对同一对不同的指定 $a,b\in R$，在[只保留关联边的图](../lean/Erdos64/TwoStepExtension.lean#L247)中有长 $2^j$ 和 $2^k-2$ 的简单路。两个指数独立，未要求两路内部不交。正文 $2^j\le2\lfloor(2t+2)/3\rfloor$、$2^k\le2\lfloor(2t+4)/3\rfloor$ 的界未写进本声明。

<details><summary>查看 Lean 类型</summary>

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

**31 · 对应结论**  [`odd_cycles_through_edge_of_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L310)

若指定的 $a,b$ 在原图相邻，同一条边在长 $2^j+1$ 与 $2^k-1$ 的简单圈上。不能由此断言可指定两圈各自的其他边。

<details><summary>查看 Lean 类型</summary>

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

**32 · 对应结论**  [`crossing_neighbor_budget`](../lean/Erdos64/TwoStepExtension.lean#L340)

任意非空点集 $A$ 的外部点中，至少有二个邻点在 $A$ 中的点数加至少有三个的点数，至多为 $2\lvert A\rvert-2$。这是计数结论，未直接构造同时避开多个点的端路。

<details><summary>查看 Lean 类型</summary>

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

**33 · 中间步骤**  [`exists_even_returns`](../lean/Erdos64/EvenReturns.lean#L40)

输入邻点集 $S$，要求其每个 $a$ 元子集在每种二染色下出现指定的同色回返。输出至少 $\lvert S\rvert-a+3$ 个邻点，在各自的同一条边上有两种近幂偶圈，且在 $x$ 处回边不同。由原图得到二染色前提另证。

<details><summary>查看 Lean 类型</summary>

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

**34 · 中间步骤**  [`count_separated_returns`](../lean/Erdos64/SeparatedReturns.lean#L127)

另需每个 $a$ 元子集有蓝边并满足 [ForcedRed](../lean/Erdos64/SeparatedReturns.lean#L49)。[Separated](../lean/Erdos64/SeparatedReturns.lean#L95)要求两个不同伙伴和两路首步不同，未要求整条路内部不交。证明这些输入及闭合到正文的全图推论须分开看。

<details><summary>查看 Lean 类型</summary>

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

## §6.11 · [正文](chapters/separators.zh.md)

<a id="f35"></a>

**35 · 对应结论**  [`small_shore_near_dyadic_cycle`](../lean/Erdos64/NearDyadicShore.lean#L626)

非空图 $D$ 单射保边映入最小阶反例，$m<n$ 且 $2m-3<n$，内部最小度至少二，二度点至多两个。得到 $4\le P=2^j\le m-1$ 和 $D$ 中的 $P+1$ 或 $P+3$ 圈。声明甚至不需正文的连通前提。

<details><summary>查看 Lean 类型</summary>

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

**36 · 对应结论**  [`near_dyadic_cycles_of_cut_vertex`](../lean/Erdos64/NearDyadicShore.lean#L797)

删点后若至少有两个分量，就恰有两个，均为 $(n-1)/2$ 阶。各分量内部各有前一条的奇圈，所用的幂可不同，点集不含已删顶点。

<details><summary>查看 Lean 类型</summary>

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

**37 · 对应结论**  [`near_dyadic_cycles_of_disjoint_two_port_blocks`](../lean/Erdos64/NearDyadicShore.lean#L920)

输入两两不交的非空块，所有外接边在块内的端点都限于两个指定位置，且每个块内点至多有一个外邻。每个至多半图的块均有对应奇圈，严格超过半图的块至多一个。

<details><summary>查看 Lean 类型</summary>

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

## §6.12 · [正文](chapters/separators.zh.md)

<a id="f38"></a>

**38 · 中间步骤**  [`order_bound_of_cyclic_sumset`](../lean/Erdos64/BlockLengthIntervals.lean#L495)

结论 $n\le 2^{\lfloor M/2\rfloor+8}M^5$ 与正文相同。输入却是整数谱族，要求端值、短差、奇差、全族和集避幂、复制尺度条件及每个至少三块的真子族和集含幂。由图的二边割和最小性导出这些前提仍用书面证明。

<details><summary>查看 Lean 类型</summary>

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

**39 · 中间步骤**  [`order_bound_of_ne_twice`](../lean/Erdos64/BlockLengthIntervals.lean#L554)

在相应的谱与复制条件下，改用每个 $b_i\ne2a_i$，得到 $n\le3M^2(M+1)$。从三正则图排除这个等号的步骤不在这条整数定理内。

<details><summary>查看 Lean 类型</summary>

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

## §6.13 · [正文](chapters/separators.zh.md)

<a id="f40"></a>

**40 · 对应结论**  [`exists_dyadic_cycle_family_avoiding_edge`](../lean/Erdos64/CycleDeletion.lean#L332)

连通、最小度至少三，$r$ 为圈秩且 $P=2^k<r\le2P$。对原图的每条指定边，有避开它的边不交简单圈族，总长为 $P$ 或 $2P$。声明允许多个圈。一般图的点不交渐近加强、把圈族合成一个圈均不是本结论。

<details><summary>查看 Lean 类型</summary>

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

## §6.14 · [正文](chapters/factors.zh.md)

<a id="f41"></a>

**41 · 对应结论**  [`theorem_six_fourteen`](../lean/Erdos64/ApexBlockReduction.lean#L215)

最小阶反例中若 $x$ 命中所有奇圈，其他点全三度时 $d(x)\ge10$，另有恰一名高度点时 $d(x)\ge11$。若 $d(x)=8$ 或 9，至少另有两名高度点。该证明的有限分类依赖原生计算。

<details><summary>查看 Lean 类型</summary>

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

## §6.15 · [正文](chapters/factors.zh.md)

<a id="f42"></a>

**42 · 对应结论**  [`theorem_six_fifteen`](../lean/Erdos64/SchurBoundaryClassification.lean#L251)

其他点全三度时，度数下界提高到十二。取等时对每个删点二分，从原图定义[实际的 Schur 补](../lean/Erdos64/SchurTranspose.lean#L10)，给出行列双射和每列的非零位置，恰为十圈与独立一边。本条不依赖原生计算。269、359 阶数界另有书面及计算步骤。

<details><summary>查看 Lean 类型</summary>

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

## §6.16 · [正文](chapters/factors.zh.md)

<a id="f43"></a>

**43 · 有限核验**  [`no_paired_admissible`](../lean/Erdos64/FiveBitLabels.lean#L43)

对五位集合和任意外部权重，排除翻转前后同时满足[给定可容许条件](../lean/Erdos64/FiveBitLabels.lean#L16)。这一有限结论不直接量化原图。由图导出标签条件、另有一个高度点时的 13 度下界等仍用书面证明。

<details><summary>查看 Lean 类型</summary>

~~~text
Erdos64.FiveBitLabels.no_paired_admissible : ∀ (p d : Erdos64.FiveBitLabels.Label) (i : Fin 5) (r : ℕ),
  ¬(Erdos64.FiveBitLabels.admissible p d r ∧
      Erdos64.FiveBitLabels.admissible (symmDiff p {i}) (symmDiff d (Finset.univ.erase i)) r)
~~~

</details>

<a id="s6-17"></a>

## §6.17 · [正文](chapters/factors.zh.md)

<a id="f44"></a>

**44 · 对应结论**  [`half_integral_two_factor_after_vertex_deletion`](../lean/Erdos64/SpanningFactors.lean#L203)

任删一点，在余下的诱导图上有对称的 $0,1/2,1$ 权重，非边为零，每点权重和为二。这是半整数分数二因子，不能据此断言有整数二因子。

<details><summary>查看 Lean 类型</summary>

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

**45 · 对应结论**  [`half_integral_two_factor_with_edge_weight`](../lean/Erdos64/SpanningFactors.lean#L247)

在原图对任意一条指定边，可预定权重为零或一，分别存在半整数分数二因子。量词是每次指定一条边，未同时指定多条。

<details><summary>查看 Lean 类型</summary>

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

**46 · 对应结论**  [`strict_fractional_two_factor`](../lean/Erdos64/SpanningFactors.lean#L384)

有一个共同的分数二因子让所有实际边的权重严格在零与一之间。此处不额外要求只用半整数。

<details><summary>查看 Lean 类型</summary>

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

**47 · 对应结论**  [`exists_optimal_path_decomposition_independent_endpoints`](../lean/Erdos64/OptimalPathDecomposition.lean#L441)

在全部最大度至多二的生成子图中最小化[无圈分量数](../lean/Erdos64/PathComponentDeficit.lean#L97)，计入孤点。存在最优解没有孤点，恰有 $2p$ 个度一点，且这些端点在原图中独立。

<details><summary>查看 Lean 类型</summary>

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

**48 · 对应结论**  [`exists_separated_induced_odd_cycles_of_positive_path_count`](../lean/Erdos64/FactorTutteBarrier.lean#L1444)

在上述最小数 $p>0$ 时，给出 $2p+2$ 条实际奇长简单圈。任意同圈点间的原图边都在圈上，圈间既无公共点也无连接边。这保证打包下界，不主张最大值恰好等于该数。

<details><summary>查看 Lean 类型</summary>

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

**49 · 对应结论**  [`least_half_integral_two_factor_odd_cycle_count_of_minimal`](../lean/Erdos64/FactorHalfWeightLift.lean#L917)

在[半权边恰好组成点不交奇圈](../lean/Erdos64/FactorHalfWeightLift.lean#L766)的半整数分数二因子中，此种奇圈数的最小值恰为 $2p$。这是带明确半权边结构的最小化问题。

<details><summary>查看 Lean 类型</summary>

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

**50 · 对应结论**  [`exists_optimal_path_decomposition_with_prescribed_cycle_endpoints`](../lean/Erdos64/FactorHalfWeightLift.lean#L1065)

先固定一族 $2p$ 条互不相邻的点不交诱导奇圈，再允许在每圈任取一点。对每种选法，存在一个有恰好 $p$ 条路径的最优分解，且端点集合恰为所选点。未将第 48 条中的 $2p+2$ 条圈作为这项任取的对象。

<details><summary>查看 Lean 类型</summary>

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

## §6.18 · [正文](chapters/factors.zh.md)

<a id="f51"></a>

**51 · 对应结论**  [`lift_simple_quotient_cycle_fourfold`](../lean/Erdos64/SmallThetaFactors.lean#L721)

给定长度 $k\ge4$ 的简单商圈，沿圈各部件须为[三种臂长之一](../lean/Erdos64/SmallThetaFactors.lean#L203)，同一部件的出入端不同、都不是极点，实际连接边首尾相接。得到长 $4k$ 的简单圈及支撑集描述。此处不需整份完美匹配，也未断言所有七点以内部件均可四倍提升。

<details><summary>查看 Lean 类型</summary>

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

**52 · 对应结论**  [`hasPowerCycle_of_port_perfect_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L830)

任意有限非空族的点不交 theta，每份至多七点。[完美匹配](../lean/Erdos64/SmallThetaQuotient.lean#L165)恰覆盖全部非极点且不用任何臂边，允许同部件内配对及商图平行边。无须预设没有四圈，宿主也可含其他顶点和边。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.Theta.hasPowerCycle_of_port_perfect_matching : ∀ {V I : Type u_1} {G : SimpleGraph V} {T : I → Erdos64.Theta G}
  [Finite I] [Nonempty I] {M : G.Subgraph},
  Erdos64.Theta.IsPortPerfectMatching T M →
    (∀ (i j : I), i ≠ j → Disjoint (T i).vertices (T j).vertices) →
      (∀ (i : I), (T i).vertices.ncard ≤ 7) → Erdos64.HasPowerCycle G
~~~

</details>

<a id="f53"></a>

**53 · 对应结论**  [`hasPowerCycle_of_partial_port_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L845)

部分匹配版要求至少有一条跨部件边，每对部件至多一条，且每个实际入端都有[合规出口](../lean/Erdos64/SmallThetaQuotient.lean#L176)，即能实现某一整组合规贡献。仅剩一条外边或仅有普通出口均不足以调用此声明。

<details><summary>查看 Lean 类型</summary>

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

**54 · 对应结论**  [`simple_quotient_not_minDegree_three`](../lean/Erdos64/SmallThetaQuotient.lean#L113)

最小阶反例中，选非空族点不交的至多七点 theta，用同一匹配在实际端口间实现任意简单商图。该商图必有度数小于三的点。无须第 53 条的合规条件，也没有对其他平行边计重的最小度结论。

<details><summary>查看 Lean 类型</summary>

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

**55 · 对应结论**  [`logarithmic_power_cycle_of_124_factor`](../lean/Erdos64/SmallThetaBranching.lean#L2313)

$m$ 份臂长全为 $(1,2,4)$，每份可独立重排三臂，配对条件同第 52 条。得到一条长度为 $2^k\le48(\lceil\log_2(m+1)\rceil+1)$、$k\ge2$ 的圈。混合三型的对数界仍需另证。

<details><summary>查看 Lean 类型</summary>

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

**56 · 对应结论**  [`exists_124_factor_with_power_cycle_lower_bound`](../lean/Erdos64/SmallThetaLower.lean#L834)

对每个 $g\ge4$，存在 $g\le m\le8\cdot3^g$ 和恰由 $m$ 份覆盖全部顶点的见证，$\lfloor\log_3 m\rfloor\le g+1$。幂长圈存在，每条均长至少 $g$。这给出无界多个 $m$ 的下界，没有对每个给定 $m$ 作此断言。

<details><summary>查看 Lean 类型</summary>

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

## §6.19 · [正文](chapters/expansion.zh.md)

<a id="f57"></a>

**57 · 对应结论**  [`exact_even_cycle_window`](../lean/Erdos64/ExpanderEvenWindow.lean#L52)

展开[完整定义](../lean/Erdos64/ExpanderExactCycles.lean#L183)，二点连通指阶数至少三、连通且任删一点仍连通。度数在三与 $D$ 之间，至多半图的每侧有至少 $h$ 倍其点数的出边，每条无向边只计一次。至少 $\eta n$ 个不同顶点处于长度至多 $m_0$ 的圈上。常数先于图和偶整数选取，充分大时 $[C\log n,c\sqrt n]$ 中每个偶长均实现。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.ExpanderExactCycles.exact_even_cycle_window : ∀ {D m₀ : ℕ} {h η : ℝ},
  0 < h → 0 < η → Erdos64.ExpanderExactCycles.ExactEvenCycleWindow D h η m₀
~~~

</details>

<a id="f58"></a>

**58 · 对应结论**  [`degree_volume_conductance_iff`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L17)

[体积](../lean/Erdos64/ExpanderVolumeGap.lean#L13)为原图中的度数和。只对体积至多半数的集合检查，等价于对每一割用较小体积归一化。这两种写法都使用体积。由按点数归一化的假设转为体积电导还需其他论证。

<details><summary>查看 Lean 类型</summary>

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

**59 · 对应结论**  [`exact_degree_even_cycle_window`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L40)

[度数矩版](../lean/Erdos64/ExpanderDegreeWindowScales.lean#L8)保留二点连通、最小度三和短圈顶点密度，要求 $0<\alpha\le1$、$\sum d^{1+\alpha}\le An$ 和固定正体积电导。区间为 $[C\log n,c/\lVert\pi\rVert_2]$，$\pi$ 为度数归一化分布。无固定最大度假设。高阶矩的降阶、仅有边扩张时排除反例及弱尾条件另论。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window : ∀ {α A h η : ℝ} {m₀ : ℕ},
  0 < α → α ≤ 1 → 0 < h → 0 < η → Erdos64.ExpanderDegreeMoments.ExactDegreeEvenCycleWindow α A h η m₀
~~~

</details>

<a id="f60"></a>

**60 · 对应结论**  [`exact_even_cycle_window_of_power_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L224)

第 57 条的扩张条件改为每个大小 $1\le s\le n/2$ 的点集有至少 $\kappa s^{1-1/d}$ 条出边，$\kappa>0$、$d>4$。区间改为 $[Cn^{2/d},c\sqrt n]$。仍需短圈顶点密度。取 $d=4$ 不满足严格不等式。

<details><summary>查看 Lean 类型</summary>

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

**61 · 对应结论**  [`exact_even_cycle_window_of_log_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L308)

若第 57 条的扩张条件换为至少 $\kappa s/(\log(2s))^a$ 条出边，$\kappa>0$、$a\ge0$ 且 $1\le s\le n/2$，区间变为 $[C(\log(2n))^{2a+1},c\sqrt n]$。端点和目标量词均已包含。

<details><summary>查看 Lean 类型</summary>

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

**62 · 对应结论**  [`eventually_hasPowerCycle_of_power_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L85)

保留第 60 条的度数、连通及[幂型扩张](../lean/Erdos64/ExpanderProfileMixing.lean#L324)，不另设短圈密度。结论是充分大时有某个幂长圈。证明在无幂长圈假设下从[线性短圈打包](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L12)补出密度，不能据此去掉整个区间定理的密度条件。

<details><summary>查看 Lean 类型</summary>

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

**63 · 对应结论**  [`eventually_hasPowerCycle_of_log_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L108)

第 61 条的[对数型扩张](../lean/Erdos64/ExpanderProfileMixing.lean#L41)同理给出某个幂长圈。$a=0$ 包含常数扩张率。这两项均保留最大度上界，不能直接用作第 59 条的无界度数矩推论。

<details><summary>查看 Lean 类型</summary>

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

**64 · 中间步骤**  [`exists_critical_profile_of_isoperimetry`](../lean/Erdos64/ExpanderCriticalProfile.lean#L247)

对任意 $b>0$，由至少 $\kappa s^{3/4}(\log(2s))^b$ 条出边得到[平移对数后的扩张函数](../lean/Erdos64/ExpanderCriticalProfile.lean#L177)，可用较小的正常数 $\kappa'$。这是等周假设的改写，尚未得到临界回返概率或稀疏割。

<details><summary>查看 Lean 类型</summary>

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

**65 · 中间步骤**  [`critical_profile_dyadic_dissipation`](../lean/Erdos64/ExpanderCriticalProfile.lean#L304)

对度数有界且满足上述函数下界的图，取非负概率向量 $f$ 和 $U=\sum f^2$。须 $U>16/n$ 且 $2^{-j-1}<U\le2^{-j}$。证明一步惰性转移后平方和减少至少[给定量](../lean/Erdos64/ExpanderCriticalProfile.lean#L289)。从这里到 $b>1/4$ 的时间尾、精确区间及线性稀疏集打包仍用书面推导。

<details><summary>查看 Lean 类型</summary>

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

## §6.20 · [正文](chapters/expansion.zh.md)

<a id="f66"></a>

**66 · 中间步骤**  [`facial_triangle_of_cubic_corner`](../lean/Erdos64/CurveTriangleJordan.lean#L1486)

[带坐标图的嵌入](../lean/Erdos64/CurvePlaneEmbedding.lean#L284)附有把各条边初段拉直的定向局部数据。若 $xpq$ 为三角形、$d(p)=3$ 且删去 $x,q$ 后连通，得到[三个角相容的旋转后继关系](../lean/Erdos64/PlanarSixHub.lean#L56)。从抽象平面性取得这些数据、推出所需连通度都须另证。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.PlanarSixHub.ChartedCurveEmbedding.facial_triangle_of_cubic_corner : ∀ {V : Type u_1} {G : SimpleGraph V}
  [inst : (v : V) → Fintype ↑(G.neighborSet v)] (D : Erdos64.PlanarSixHub.ChartedCurveEmbedding G) {x p q : V}
  (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q),
  G.degree p = 3 → (SimpleGraph.induce {x, q}ᶜ G).Connected → Erdos64.PlanarSixHub.FacialTriangle D.rotation xp xq pq
~~~

</details>

<a id="f67"></a>

**67 · 对应结论**  [`consecutive_spoke_deletion_cofacial`](../lean/Erdos64/PlanarSixHubDeletion.lean#L287)

在有限的带坐标图嵌入中，从六度点任一邻点开始，按旋转顺序删除[连续三条辐边](../lean/Erdos64/PlanarSixHubDeletion.lean#L183)。三个外端均在余图补集的同一个连通分量的边界上。共面性本身无须排除短圈或限制其他度数。

<details><summary>查看 Lean 类型</summary>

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

**68 · 对应结论**  [`partner_deletion_cofacial`](../lean/Erdos64/PlanarPartnerDeletion.lean#L216)

$p,q$ 在六度点 $x$ 处连续，$k$ 在这一对之前或之后紧邻。删去 $p,q$ 和 $xk$ 后，保留的 $p$ 邻点 $u$、$q$ 邻点 $v$ 与 $k$ 共面。这里只证明共面，三点不同、度数和独立性另由伙伴边与禁圈条件保证。

<details><summary>查看 Lean 类型</summary>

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

**69 · 中间步骤**  [`consecutive_spoke_distance_bounds`](../lean/Erdos64/PlanarPortDistances.lean#L254)

**显式输入**为[共面三端口门槛定理](../lean/Erdos64/PlanarPortDistances.lean#L226)。假定原图除六度点外全三度，且无 $4,8,16,32$ 圈，在第 67 条删图中最大端距至多七，端口独立则至多六。距离可先取无穷。此声明仍以门槛定理为前提。

<details><summary>查看 Lean 类型</summary>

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

**70 · 中间步骤**  [`partner_deletion_distance_bound`](../lean/Erdos64/PlanarPortDistances.lean#L283)

沿用第 69 条的假设，在第 68 条中另要求 $p,q$ 相邻。得到两个不邻接 $x$ 且异于 $x$ 的外邻，连同 $k$ 共三个不同端口，最大端距至多六。这仍没有穷尽原图的可延拓邻域。

<details><summary>查看 Lean 类型</summary>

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

**71 · 有限核验**  [`baseArcs_return_lower_bound`](../lean/Erdos64/PlanarPortCertificate.lean#L347)

四张表、每张 720 个起点。取首边后，沿[不立即回头且首次返回根的路线](../lean/Erdos64/PlanarPortCertificate.lean#L136)，包括首边在内的双倍权至少 66。以旋转归约起点，前 144 个用[内核计算](../lean/Erdos64/PlanarPortCertificate.lean#L320)。这不是对六度点邻域的穷举。

<details><summary>查看 Lean 类型</summary>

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

**72 · 中间步骤**  [`shortCycle_of_splice`](../lean/Erdos64/PlanarPortSplice.lean#L221)

给定满足[接线及局部转弯不等式](../lean/Erdos64/PlanarPortSplice.lean#L15)的拼图，如果拼图已有 $4,8,16,32$ 圈之一，原部件也有其一。结论方向是从拼图传回部件，未在此证明拼图一定有这样的圈。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.PlanarSixHub.PortCertificate.Wiring.shortCycle_of_splice : ∀ {V : Type u_1} {G : SimpleGraph V} {r : Fin 4}
  (W : Erdos64.PlanarSixHub.PortCertificate.Wiring G r),
  Erdos64.PlanarSixHub.HasSixHubShortCycle W.splice → Erdos64.PlanarSixHub.HasSixHubShortCycle G
~~~

</details>

<a id="f73"></a>

**73 · 中间步骤**  [`exists_cubic_of_threshold`](../lean/Erdos64/PlanarPortSplice.lean#L508)

恰有三个不同二度端口，其余点三度。若三对距离排序后逐坐标达到[四行门槛之一](../lean/Erdos64/PlanarPortDistances.lean#L126)，存在三正则拼图，且使用接线的简单圈均长至少 33。该声明不含平面嵌入。应用外部平面三正则定理之前仍须证明拼图平面。

<details><summary>查看 Lean 类型</summary>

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

**74 · 中间步骤**  [`mem_component_of_nonseparating_union`](../lean/Erdos64/PlanarWinding.lean#L435)

复平面上闭集 $S,K$ 的交预连通，$a,b$ 分别在两个补集内同分量。还假设 $a$ 在并集补集中的分量有界，才推出 $b$ 属于这个分量。这是拓扑引理，不能直接当作拼图平面性的证明。

<details><summary>查看 Lean 类型</summary>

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

**75 · 对应结论**  [`exists_injective_path_subset`](../lean/Erdos64/PathArc.lean#L375)

任意度量空间中，给定端点不同的一条连续路径，可在其像内找到端点相同的单射路径。只保证像的包含关系，不要求原路径单射或能删去有限多段。

<details><summary>查看 Lean 类型</summary>

~~~text
@Erdos64.exists_injective_path_subset : ∀ {X : Type u_1} [inst : MetricSpace X] {a b : X} (p : Path a b),
  a ≠ b → ∃ arc, Function.Injective ⇑arc ∧ Set.range ⇑arc ⊆ Set.range ⇑p
~~~

</details>

<a id="f76"></a>

**76 · 对应结论**  [`exists_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L947)

对有限图的[普通曲线嵌入](../lean/Erdos64/CurvePlaneEmbedding.lean#L13)，二度点若在一个补分量的边界上，就有从该点出发的简单弧，参数 $(0,1]$ 的部分全在这个分量中。这里不需要第 66 条的定向坐标图。

<details><summary>查看 Lean 类型</summary>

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

**77 · 对应结论**  [`exists_disjoint_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L995)

任意有限族不同二度端口均位于同一补分量的边界时，可以同时选取上述弧，连同两端在内的像两两不交。未要求其余顶点均为三度。

<details><summary>查看 Lean 类型</summary>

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

**78 · 对应结论**  [`exists_outer_face_with_bivalent_access`](../lean/Erdos64/PlanarOuterFace.lean#L275)

先给定原嵌入中不在图迹上的一点及其所在面的上述端口。存在同图的新嵌入，使指定端口都有互不相交的通路到含某个大圆盘外全部点的面。此处可改变嵌入。

<details><summary>查看 Lean 类型</summary>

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

**79 · 对应结论**  [`exists_bivalent_circle_access`](../lean/Erdos64/PlanarPortRouting.lean#L421)

可使整个图迹严格位于同一圆盘内，端口到圆周的简单弧两两不交，且仅在终点到达圆周。未预定圆周终点及其次序。将这些圆盘沿平面底图接成平面拼图、引入三正则平面定理并核验最后的邻域枚举，仍是完整六度点结论的其他步骤。

<details><summary>查看 Lean 类型</summary>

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
