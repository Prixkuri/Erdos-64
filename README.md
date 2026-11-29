# Erdős-64

The Erdős–Gyárfás conjecture asks whether every nonempty finite simple graph of minimum degree at least three contains a simple cycle of length exactly $2^k$ for some $k\ge2$. The general problem remains open. This repository collects results under additional hypotheses, restrictions on a possible counterexample, and Lean proofs of the results identified below. [Problem 64](https://www.erdosproblems.com/64)

| Results and proofs | English | 中文 |
| --- | --- | --- |
| Stage results, with the hypotheses and proof status of each family | [Results](docs/results.en.md) | [阶段成果与证明](docs/results.zh.md) |
| Theorem 4, from the even-girth hypothesis to a cycle in the original graph | [Proof](docs/theorem-4.en.md) | [定理 4 详证](docs/theorem-4.zh.md) |
| Edge avoidance, pentagon switches, six-port reconnection and planar completions | [Results and proofs](docs/structural-results.en.md) | [结构结果与证明](docs/structural-results.zh.md) |

## 形式化验证范围

原猜想仍然开放。定理 4 已在 Lean 中从原图假设推出幂长简单圈。§4.5 已证明存在与图的阶数、最大度均无关的**普通围长**门槛，并证明反例必有线性多个顶点不交的有界长圈。§6.8 的二部降阶、§6.11 的小岸结论、§6.13 避开指定边的圈族**总长**定理，以及 §6.14 的度数下界也有完整的 Lean 声明。

§4.6 将门槛加强为固定的**偶围长**，即允许短奇圈。这项加强和线性个小 theta 的打包目前有书面证明，Lean 已覆盖拆点、打包归约及部分仙人掌引理。§§1–3 的五环和六环分类、§4.8 的删点归约，以及 §§6.9–6.10、6.12、6.15–6.16 的进一步结论均为部分形式化。§5 的 370 点图已验证三正则性及一个 64 圈，完整禁长与构造上界另有计算和书面论证。11 月 29 日的分隔集、匹配和端口结果也按书面证明列出。各项假设与其余结论见[中文阶段成果](docs/results.zh.md)。

## Results proved in Lean

Section numbers refer to the stage results. A counterexample is a graph satisfying the degree condition and containing no power-of-two cycle. Where minimum order is required, the comparison is with counterexamples of **all** orders in the stated graph class.

| Result | What the declaration proves |
| --- | --- |
| Theorem 4 · high **even** girth | For $n\ge 2^{2^{400}}$, excluding every even cycle of length at most $10^6\log_2\log_2 n$ forces a power-of-two simple cycle in the input graph. No maximum-degree bound is imposed. [Declaration](lean/Erdos64/TheoremFour.lean) · [Exact hypotheses](lean/Erdos64/HighEvenGirth.lean) |
| §4.5 · fixed **ordinary** girth | An absolute girth threshold suffices, with no maximum-degree or order restriction. Every $n$-vertex counterexample contains at least $cn$ pairwise vertex-disjoint cycles of length at most an absolute $L$. In that same packing, at most as many cycles are odd as there are vertices in any set meeting all odd cycles. [Reader-facing statement](lean/checks/section45/Paper45.lean) · [Proof](lean/Erdos64/FixedGirthConclusion.lean) |
| §6.8 · bipartite reduction | A bipartite graph containing a cycle and having at most three vertices of degree below three either contains a power-of-two cycle or yields a smaller counterexample. Consequences for a minimum-order counterexample include strict neighborhood expansion for nonempty independent sets and an odd cycle after edge deletion. [Declarations](lean/Erdos64/BipartiteCore.lean) |
| §6.11 · small shores | Under the size and low-degree hypotheses, a small shore in a minimum-order counterexample contains an odd cycle of length $P+1$ or $P+3$ for a power of two $P$. The cut-vertex and two-port block consequences are also formalized. [Declarations](lean/Erdos64/NearDyadicShore.lean) |
| §6.13 · total length avoiding one edge | In a connected graph of minimum degree at least three, fix an edge and a power of two $P$ with $P<r\le2P$, where $r$ is the cycle rank. There is a family of edge-disjoint simple cycles avoiding the edge, of **total** length $P$ or $2P$. There can be more than one cycle. [Declaration](lean/Erdos64/CycleDeletion.lean) |
| §6.14 · degree of an odd-cycle transversal vertex | In a minimum-order counterexample where every odd cycle passes through $x$, the degree of $x$ is at least ten if all other vertices have degree three, and at least eleven if exactly one other vertex has degree above three. [Declaration](lean/Erdos64/ApexBlockReduction.lean) |

## Partial formalizations and written results

| Result | Checked in this repository | Remaining written argument |
| --- | --- | --- |
| §§1–3 · shortest cycles, pentagons, hexagons | Local path and length lemmas and selected finite return, cluster and gluing classifications. [Local lemmas](lean/Erdos64/Stage.lean) · [Pentagons](lean/Erdos64/PentagonReturns.lean) · [Hexagons](lean/Erdos64/TriangleHexagons.lean) | The complete graph-class theorems and some lifting and classification steps. |
| §4.5 · auxiliary target-length construction | The assembled ring realizes each target satisfying the midpoint, width and residue conditions. [Target window](lean/checks/section45/Paper45.lean) | Constructing such a ring for each prescribed target under the weaker expansion hypotheses of Proposition 5.1. The two §4.5 headline results above are complete. |
| §§4.6–4.7 · bounded-size theta graphs and adjustable short cycles | Extracting an even cycle from a theta, packing from a hitting bound, port-preserving vertex splitting and parts of the cactus/forest argument. [Theta](lean/Erdos64/ShortTheta.lean) · [Splitting](lean/Erdos64/ThetaSplitObstructions.lean) · [Random forest](lean/Erdos64/ThetaRandomForest.lean) | The full bounded-degree forcing and limit argument, the absolute **even**-girth threshold, linear packing of bounded-size theta graphs, and the two-exit strengthening. |
| §4.8 · deletion and treewidth | Finite series/parallel transitions and the implication from an appropriate realized leaf-block decomposition. [Leaf block](lean/Erdos64/ApexLeafBlock.lean) | Obtaining the decomposition from the original graph, the two-deletion reduction, and the general transversal and subdivision-packing bounds. |
| §5 · finite constructions | The 370-vertex graph is cubic and has an explicit 64-cycle. Further finite checks concern the base graphs and replacement pieces. [370-vertex witness](lean/Erdos64/Witness370.lean) · [Splicing checks](lean/Erdos64/SpliceCertificate.lean) | The full cycle exclusions, extremal bounds and optimality arguments, including the 8,862-vertex bound. A cycle witness alone establishes no exclusion at shorter lengths. |
| §§6.9–6.10, 6.12, 6.15–6.16 · odd cycles, paths and degree bounds | Selected deletion and prescribed-endpoint results, sumsets with given endpoint spectra, and parts of the boundary-matrix and finite-label classifications. [Odd cycles](lean/Erdos64/SplitOddCycles.lean) · [Endpoint paths](lean/Erdos64/TwoStepExtension.lean) · [Sumsets](lean/Erdos64/BlockLengthIntervals.lean) · [Boundary matrices](lean/Erdos64/SchurBoundaryWeight.lean) | The additional path-avoidance variants, realizing all spectrum hypotheses in an arbitrary block decomposition, and the full strengthened degree classifications. |
| Other results | Some local parity and length lemmas. [Cut parity](lean/Erdos64/EdgeCutParity.lean) | The remaining §§6.1–6.7 applications, the large-order vertex-disjoint packing in §6.13, §§6.17–6.18, and the November 29 structural results are presented as written results. Computational checks have the scope stated in the notes. |

## Reproducing the Lean checks

The toolchain is Lean 4.24.0. The Lake manifest pins mathlib and its dependencies. From a clone with Lean's toolchain manager and Git available, run

```sh
cd lean
lake exe cache get
lake build Erdos64
lake env lean checks/section45/Paper45.lean
```

The last command checks the §4.5 statements and prints the dependencies on axioms of four declarations, including `Section45Audit.paper45`. Each gives `propext`, `Classical.choice` and `Quot.sound`. Several finite checks elsewhere use `native_decide` and rely on native evaluation. In particular §6.14 also depends on `Lean.ofReduceBool` and `Lean.trustCompiler`. The bundled graph data are compile-time inputs to two of the finite checks. [Library entry point](lean/Erdos64.lean) · [Graph data](lean/data)

The 620-vertex base graph comes from the House of Graphs cage catalogue. Adapted Lean sources in the Liu–Montgomery development carry their upstream notices and Apache 2.0 license. [Catalogue entry (graph6)](https://houseofgraphs.org/data/cages/k3_g15_n620.g6) · [Upstream license](lean/Erdos64/LiuMontgomery/LICENSE)
