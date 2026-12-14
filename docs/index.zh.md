# 研究归档分节目录

[English](index.en.md) · [归档首页](../README.md) · [专题目录](library.zh.md) · [Lean 范围](lean.zh.md) · [正文与声明对照](fidelity.zh.md) · [计算复核](computations.zh.md)

**一般猜想仍未解决。** 这 14 章沿用原来的定理与分节编号，给出主文及证明。部分长证明、补充定理和程序单列为专题。每章开头说明形式化范围。若要引用 Lean 结果，请同时核对对应声明的前提和结论。

首次阅读可从[阶段成果概览](results.zh.md)和[结构结果](structural-results.zh.md)开始。另见[定理 4 的完整证明](theorem-4.zh.md)和[逐项公理](declarations.zh.md)。

[主文以外的补充材料](#supplements) · [专题目录](library.zh.md#topics)

<a id="contents"></a>

## 主文

| 编号 | 章节 | 分节 |
| --- | --- | --- |
| §§1–3 | [最短圈、五环和六环](chapters/short-cycles.zh.md) | [展开目录](#c01) |
| §4 | [偶围长、固定围长与树宽](chapters/girth.zh.md) | [展开目录](#c02) |
| §5 | [有限构造给出的上界](chapters/constructions.zh.md) | [展开目录](#c03) |
| §§6.1–6.8 | [指定外耳、长度与二部降阶](chapters/reductions.zh.md) | [展开目录](#c04) |
| §§6.9–6.13 | [奇圈、分隔与圈族总长](chapters/separators.zh.md) | [展开目录](#c05) |
| §§6.14–6.18 | [横截点度数、生成因子与小 theta](chapters/factors.zh.md) | [展开目录](#c06) |
| §§6.19–6.21 | [精确偶圈、平面六度点与圈空间](chapters/expansion.zh.md) | [展开目录](#c07) |
| §§6.22–6.30 | [对称性、单值群与小割](chapters/symmetry.zh.md) | [展开目录](#c08) |
| §§6.31–6.42 | [匹配的次序、弦跨度与宽度](chapters/matchings.zh.md) | [展开目录](#c09) |
| §§6.43–6.54 | [端路、换路与打包](chapters/ports.zh.md) | [展开目录](#c10) |
| §§6.55–6.66 | [边数、曲面与扩张图删点](chapters/sparsity.zh.md) | [展开目录](#c11) |
| §§6.67–6.78 | [度数界、枢纽与二因子](chapters/degrees.zh.md) | [展开目录](#c12) |
| §§6.79–6.88 | [可调圈与两端网络](chapters/networks.zh.md) | [展开目录](#c13) |
| §§6.89–6.94 | [匹配弦、标记与直径四](chapters/latest.zh.md) | [展开目录](#c14) |

<a id="c01"></a>

### [§§1–3 · 最短圈、五环和六环](chapters/short-cycles.zh.md)

> 部分形式化。Lean 核验了若干路径、长度和有限分类引理，三项全图结论仍需书面证明。

- [一、从最短环构造指定长度](chapters/short-cycles.zh.md#sec-1)
- [二、五环怎样保证全图中有二次幂环](chapters/short-cycles.zh.md#sec-2)
- [三、六环覆盖与沿边粘合](chapters/short-cycles.zh.md#sec-3)

[返回主文目录](#contents)

<a id="c02"></a>

### [§4 · 偶围长、固定围长与树宽](chapters/girth.zh.md)

> 定理 4 与 §4.5 的固定普通围长、线性短圈打包已有 Lean 证明。§§4.6–4.8 及部分指定长度的推导只完成部分形式化。

- [4.1　先把任意高次点上的三角形分开处理](chapters/girth.zh.md#sec-4-1)
- [4.2　给底边赋予在原图中可以精确实现的长度](chapters/girth.zh.md#sec-4-2)
- [4.3　三种情形都给出严格的谱余量](chapters/girth.zh.md#sec-4-3)
- [4.4　让所得环投影后仍然简单](chapters/girth.zh.md#sec-4-4)
- [4.5 普通围长只需超过一个绝对常数](chapters/girth.zh.md#sec-4-5)
- [4.6 任意最大度时，短偶环和小 theta 必须线性出现](chapters/girth.zh.md#sec-4-6)
- [4.7 短环上的两个外端点与有界度下的四点细分](chapters/girth.zh.md#sec-4-7)
- [4.8 一点删除后的四环、八环，以及一般反例中的四点细分横截数](chapters/girth.zh.md#sec-4-8)

[返回主文目录](#contents)

<a id="c03"></a>

### [§5 · 有限构造给出的上界](chapters/constructions.zh.md)

> 部分形式化。Lean 证明 370 点图三正则且有 64 圈。禁长与部件最优性另依赖程序和书面证明。

- [370、9,076 和 8,862 点构造的复核入口](computations.zh.md)

[返回主文目录](#contents)

<a id="c04"></a>

### [§§6.1–6.8 · 指定外耳、长度与二部降阶](chapters/reductions.zh.md)

> §§6.1–6.7 主要是书面结果。§6.8 的三低度点二部降阶、独立集严格扩张及删边后仍有奇圈已有 Lean 证明。

- [6.1 三环和五环上的二次幂长外耳](chapters/reductions.zh.md#sec-6-1)
- [6.2 让同一条简单环穿过许多可调部件](chapters/reductions.zh.md#sec-6-2)
- [6.3 固定同一对端口](chapters/reductions.zh.md#sec-6-3)
- [6.4 多个短环同时收缩](chapters/reductions.zh.md#sec-6-4)
- [6.5 把接近二次幂的见证固定在同一尺度](chapters/reductions.zh.md#sec-6-5)
- [6.6 用同一条外耳同时检验两个幂长目标](chapters/reductions.zh.md#sec-6-6)
- [6.7 最小反例中远离三度三角形的三个点](chapters/reductions.zh.md#sec-6-7)
- [6.8 二部子图的三个低度点](chapters/reductions.zh.md#sec-6-8)

[返回主文目录](#contents)

<a id="c05"></a>

### [§§6.9–6.13 · 奇圈、分隔与圈族总长](chapters/separators.zh.md)

> Lean 已证明部分删点、端路与小岸命题，以及 §6.13 的避边圈族总长定理。奇圈二择一与分解步骤仍需书面论证。

- [6.9 两个不交奇环与唯一的公共顶点](chapters/separators.zh.md#sec-6-9)
- [6.10 同一对指定端点的两种近二次幂路长](chapters/separators.zh.md#sec-6-10)
- [6.11 小割两侧的奇环及其长度](chapters/separators.zh.md#sec-6-11)
- [6.12 二边割围成一圈时，至少一块有多大](chapters/separators.zh.md#sec-6-12)
- [6.13 指定若干条不交简单环的总长](chapters/separators.zh.md#sec-6-13)

[返回主文目录](#contents)

<a id="c06"></a>

### [§§6.14–6.18 · 横截点度数、生成因子与小 theta](chapters/factors.zh.md)

> Lean 已证明指定横截点度数界、十二度取等支撑、二因子亏额及小 theta 混接主命题。加强的度数分类与混合类型长度界另列。

- [6.14 所有奇环经过一个点时排除八度边界](chapters/factors.zh.md#sec-6-14)
- [6.15 唯一高度点的十度排除与十二度残余](chapters/factors.zh.md#sec-6-15)
- [6.16 奇环横截点两侧的高度点](chapters/factors.zh.md#sec-6-16)
- [6.17 任意最小反例的生成二因子与不交奇环](chapters/factors.zh.md#sec-6-17)
- [6.18 小 theta 的拼接与单环长度](chapters/factors.zh.md#sec-6-18)

[返回主文目录](#contents)

<a id="c07"></a>

### [§§6.19–6.21 · 精确偶圈、平面六度点与圈空间](chapters/expansion.zh.md)

> Lean 已证明 §6.19 的四类精确偶长区间。四维临界情形与 §6.20 仅有部分形式化。§6.21 的新增结论未作端到端验证。

- [6.19 扩张图中从对数阶到平方根阶的精确偶圈长](chapters/expansion.zh.md#sec-6-19)
- [6.20 平面图中唯一六度点](chapters/expansion.zh.md#sec-6-20)
- [6.21 圈空间给出的总长度与单圈的区别](chapters/expansion.zh.md#sec-6-21)

[返回主文目录](#contents)

<a id="c08"></a>

### [§§6.22–6.30 · 对称性、单值群与小割](chapters/symmetry.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.22 充分大的点传递图和边传递图](chapters/symmetry.zh.md#sec-6-22)
- [6.23 有界轨道数、四点割和双 Cayley 图](chapters/symmetry.zh.md#sec-6-23)
- [6.24 三匹配图的二步、三步幂零单值群](chapters/symmetry.zh.md#sec-6-24)
- [6.25 一般反例的置换群与匹配结构](chapters/symmetry.zh.md#sec-6-25)
- [6.26 至多两个顶点轨道](chapters/symmetry.zh.md#sec-6-26)
- [6.27 从割点反例到二点连通反例](chapters/symmetry.zh.md#sec-6-27)
- [6.28 一条指定边上的不同圈长数](chapters/symmetry.zh.md#sec-6-28)
- [6.29 指定三边割中的两条边](chapters/symmetry.zh.md#sec-6-29)
- [6.30 反复收缩三角形与相交四圈](chapters/symmetry.zh.md#sec-6-30)

[返回主文目录](#contents)

<a id="c09"></a>

### [§§6.31–6.42 · 匹配的次序、弦跨度与宽度](chapters/matchings.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.31 部件的匹配与同一底圈的长度](chapters/matchings.zh.md#sec-6-31)
- [6.32 最长圈外有多少不同的桥](chapters/matchings.zh.md#sec-6-32)
- [6.33 每个匹配在有界点集内迫出的简单圈](chapters/matchings.zh.md#sec-6-33)
- [6.34 Hamilton 圈上的弦跨度](chapters/matchings.zh.md#sec-6-34)
- [6.35 多个六圈的匹配能否同时延拓](chapters/matchings.zh.md#sec-6-35)
- [6.36 任意简单圈的两种弦跨度](chapters/matchings.zh.md#sec-6-36)
- [6.37 偶圈上弦跨度的分布](chapters/matchings.zh.md#sec-6-37)
- [6.38 最长偶圈的外耳](chapters/matchings.zh.md#sec-6-38)
- [6.39 匹配怎样改变圆周次序](chapters/matchings.zh.md#sec-6-39)
- [6.40 长圈族、曲面亏格与匹配次序](chapters/matchings.zh.md#sec-6-40)
- [6.41 分布广的匹配与同一底圈上的独立换路](chapters/matchings.zh.md#sec-6-41)
- [6.42 树宽四且允许若干低度点的二部图](chapters/matchings.zh.md#sec-6-42)

[返回主文目录](#contents)

<a id="c10"></a>

### [§§6.43–6.54 · 端路、换路与打包](chapters/ports.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.43 端路长度的公差、桥与指定总长圈族](chapters/ports.zh.md#sec-6-43)
- [6.44 指定入口的换路、商圈打包与嵌套小割](chapters/ports.zh.md#sec-6-44)
- [6.45 三端口归约、等深树与三角形展开](chapters/ports.zh.md#sec-6-45)
- [6.46 平面底图删去相邻两点后的圈长](chapters/ports.zh.md#sec-6-46)
- [6.47 双圈匹配的四条横边与树宽四的低度点](chapters/ports.zh.md#sec-6-47)
- [6.48 双圈匹配的和集与单个偶圈的匹配弦](chapters/ports.zh.md#sec-6-48)
- [6.49 三正则反例的奇圈与同圈换路](chapters/ports.zh.md#sec-6-49)
- [6.50 长偶圈上有多少顶点只关联长弦](chapters/ports.zh.md#sec-6-50)
- [6.51 在一个 Hamilton 圈上同时缩短多少](chapters/ports.zh.md#sec-6-51)
- [6.52 两条弧之间只需正比例的匹配边同序](chapters/ports.zh.md#sec-6-52)
- [6.53 同一幂长的打包与指定端点路的缩短](chapters/ports.zh.md#sec-6-53)
- [6.54 循环五边连通图的直径、嵌套小割与双端局部极限](chapters/ports.zh.md#sec-6-54)

[返回主文目录](#contents)

<a id="c11"></a>

### [§§6.55–6.66 · 边数、曲面与扩张图删点](chapters/sparsity.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.55 一般最小反例的边数](chapters/sparsity.zh.md#sec-6-55)
- [6.56 叶块的过根圈长与 Hamilton 圈上的匹配弦](chapters/sparsity.zh.md#sec-6-56)
- [6.57 稀少高度点的识别与三边割两岸的奇圈](chapters/sparsity.zh.md#sec-6-57)
- [6.58 二部化删边数、亏格与四、八、十六圈](chapters/sparsity.zh.md#sec-6-58)
- [6.59 平面六边形面的八圈分类与循环四边割](chapters/sparsity.zh.md#sec-6-59)
- [6.60 双圈及单 Hamilton 圈匹配的强频率](chapters/sparsity.zh.md#sec-6-60)
- [6.61 射影平面生成子图与最小反例的五边割](chapters/sparsity.zh.md#sec-6-61)
- [6.62 一般反例的平面边数缺口与等长降阶](chapters/sparsity.zh.md#sec-6-62)
- [6.63 二点连通扩张图删点后的精确偶圈](chapters/sparsity.zh.md#sec-6-63)
- [6.64 双圈匹配的半圈平均段数与八圈分割](chapters/sparsity.zh.md#sec-6-64)
- [6.65 双圈匹配的正比例窗口与两种主要跨度](chapters/sparsity.zh.md#sec-6-65)
- [6.66 原图闭迹的三正则展开与奇圈打包](chapters/sparsity.zh.md#sec-6-66)

[返回主文目录](#contents)

<a id="c12"></a>

### [§§6.67–6.78 · 度数界、枢纽与二因子](chapters/degrees.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.67 无四圈、八圈时的最大度与三角形数](chapters/degrees.zh.md#sec-6-67)
- [6.68 少量顶点的度数和与幂圈长度](chapters/degrees.zh.md#sec-6-68)
- [6.69 只禁四、八、十六圈的最大度](chapters/degrees.zh.md#sec-6-69)
- [6.70 删去枢纽后的两端路长](chapters/degrees.zh.md#sec-6-70)
- [6.71 十六圈约束下的度数和](chapters/degrees.zh.md#sec-6-71)
- [6.72 公共枢纽与有限部件覆盖](chapters/degrees.zh.md#sec-6-72)
- [6.73 周期十六的相邻挂枝封口](chapters/degrees.zh.md#sec-6-73)
- [6.74 二点割的三座分量与大割集的奇圈数](chapters/degrees.zh.md#sec-6-74)
- [6.75 同一对端点的多条幂长路与大周期的整数条件](chapters/degrees.zh.md#sec-6-75)
- [6.76 奇圈横截点之外的指定路径](chapters/degrees.zh.md#sec-6-76)
- [6.77 同时缩短多条指定两步路](chapters/degrees.zh.md#sec-6-77)
- [6.78 同一段圈弧的长度变化与三点割的二因子](chapters/degrees.zh.md#sec-6-78)

[返回主文目录](#contents)

<a id="c13"></a>

### [§§6.79–6.88 · 可调圈与两端网络](chapters/networks.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.79 两端部件组成的七条可调底圈](chapters/networks.zh.md#sec-6-79)
- [6.80 任意两点的端路与两岸的奇偶圈长](chapters/networks.zh.md#sec-6-80)
- [6.81 最小反例中靠近幂长的简单偶圈](chapters/networks.zh.md#sec-6-81)
- [6.82 两端网络的十二步端路与七圈的伸长](chapters/networks.zh.md#sec-6-82)
- [6.83 三角形收缩后原单点之间的边](chapters/networks.zh.md#sec-6-83)
- [6.84 可调部件的浅子式与分隔集](chapters/networks.zh.md#sec-6-84)
- [6.85 大树宽迫出的原单点路打包](chapters/networks.zh.md#sec-6-85)
- [6.86 临界两端网络的分解与端路谱](chapters/networks.zh.md#sec-6-86)
- [6.87 小直径图删边后的四圈与八圈](chapters/networks.zh.md#sec-6-87)
- [6.88 临界并联网络与指定首末边](chapters/networks.zh.md#sec-6-88)

[返回主文目录](#contents)

<a id="c14"></a>

### [§§6.89–6.94 · 匹配弦、标记与直径四](chapters/latest.zh.md)

> 本章新增结论按书面或计算材料列出，未作端到端 Lean 验证。

- [6.89 三正则图的二因子与单一跨度](chapters/latest.zh.md#sec-6-89)
- [6.90 诱导路上的不同外邻](chapters/latest.zh.md#sec-6-90)
- [6.91 端路长度差与高围长网络](chapters/latest.zh.md#sec-6-91)
- [6.92 三度点分量与最小反例的围长](chapters/latest.zh.md#sec-6-92)
- [6.93 树上的两类距离与二群的最大轨道](chapters/latest.zh.md#sec-6-93)
- [6.94 直径四的两端图删边](chapters/latest.zh.md#sec-6-94)

[返回主文目录](#contents)

<a id="supplements"></a>

## 主文以外的补充材料

以下结果补充或细化主文。它们没有本仓库的端到端 Lean 证明。各节注明哪些结论依赖程序。

### 两类标记与最大轨道

- [标记树](notes/eg64-dec10-two-mark-tree.zh.md)的证明确立了树上的距离限制。[标记仙人掌](notes/eg64-dec10-two-mark-all-cacti.zh.md)用有限表处理任意多座圈。对至少两点的连通仙人掌，若叶子兼有 $F,D$ 两标、二度点至少有一标，必有幂圈，或有不同 $F$ 端点间长 $2^j-1$（$j\ge1$）的简单路，或有不同 $D$ 端点间长 $2^j-2$（$j\ge2$）的简单路。[递归表复核](notes/eg64-dec10-recursive-cactus-audit.zh.md)与[终端三角形的反例](notes/eg64-dec10-cactus-terminal-triangle.zh.md)说明了哪些替换可用。
- [最大轨道](notes/eg64-dec10-largest-orbits.zh.md)把这项结论用于二群作用。每个最大轨道分量都含 theta，分量至少有 16 点则来自另一项有限枚举。一般标记图的版本已经包含原猜想。[长臂](notes/eg64-dec10-two-mark-theta.zh.md)、[短臂](notes/eg64-dec10-short-theta.zh.md)和[奇臂挂树](notes/eg64-dec10-odd-theta-branches.zh.md)给出部分排除及必要条件。[压缩检查](computations.zh.md)仅验证输入的长度类与深度约束。
- [中点带翻转边的二重覆盖](notes/eg64-dec10-double-cover-midpoints.zh.md)给出一个独立的书面判据。底图为最小度至少三的无环边多重图，至多两条边不细分，其余各细分一次，同一对端点间至多一条未细分边。任意二重覆盖中，若在每个新中点的两个原像间加边，就有幂圈。另有三正则图中无不动点对合翻转边数的界。

### 删点、指定边与端路

- [删去任意两点](notes/eg64-dec10-separator-theta-shores.zh.md)给出书面结论。在最小度至少三且无四圈、八圈的图中，删去任意两点后，每个分量都含一个 theta。这个结论不要求反例极小。
- [直径三](notes/eg64-dec10-compact-shore.zh.md)与[直径四](notes/eg64-dec10-native-shore-d4.zh.md)均有计算机辅助证明。距离在补边图中量，见证圈只用实边。前者保证 4 或 8，后者保证 4、8 或 16。两者都允许任意指定删一条边后逐分量应用相应推论。
- [端路长度的计算排除](notes/eg64-dec10-external.zh.md)无需直径上界。若 $H+st$ 二连通，$s,t$ 至少二度，其余点至少三度，且 $H$ 无四、八、十六圈，则 $H$ 有至少十六步的简单端路。这给出二连通最小度三图在相同禁圈条件下每条边都在至少十七步的圈上。[临界并联块的排除](notes/eg64-dec10-terminal.zh.md)和[指定首末边](notes/eg64-dec10-four-terminal-paths.zh.md)还需要相对于最小反例的阶数条件。

### 双圈匹配的不同假设

- [有界对齐间隔](notes/eg64-cycle-permutation-rung-obstruction.zh.md)给出最短幂圈的对数阶上界，间隔二已有同阶下界例。该笔记另列两条开路径和轨长 28 的有限枚举。
- [有限条模直线](notes/eg64-cycle-permutations-covered-by-modular-lines.zh.md)与[小倍增集合](notes/eg64-cycle-permutations-with-small-doubling.zh.md)在所述高覆盖比例下给出线性多个点不交、同一有界幂长的圈。[位移矩](notes/eg64-cycle-matchings-with-one-displacement-moment.zh.md)与[相位支撑](notes/eg64-cycle-matchings-open-phase-support.zh.md)给出另一类充分条件及无幂圈序列的必要条件。各条件均未覆盖任意匹配。

[返回主文目录](#contents) · [按主题查找全部证明](library.zh.md)
