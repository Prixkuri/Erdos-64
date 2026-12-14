# 专题材料与证明目录

[English](library.en.md) · [归档首页](../README.md) · [分节目录](index.zh.md) · [Lean 范围](lean.zh.md) · [正文与声明对照](fidelity.zh.md) · [计算复核](computations.zh.md)

469 份专题材料均有中文全文，N001–N148 另有完整英文版。主文 14 章、形式化对照及复核说明均为中英双语。下方按主题分组，编号沿用文件名顺序，便于互引。

状态针对本篇主要命题。已经形式化的输入不会自动使新推论获得同样的保证。“直接推论”须按笔记所列步骤特化已证定理。数字链接指向 79 项对照中的相关条目，可核对实际类型。篇数按文件统计，同一结果的几个版本可能分别计入。

[按证明状态找 Lean 材料](#lean-notes) · [按主题查找](#topics)

| 证明状态 | 篇数 |
| --- | ---: |
| 主命题 Lean | 11 |
| Lean 定理的直接推论 | 2 |
| 部分 Lean | 27 |
| 书面 | 286 |
| 书面与计算 | 129 |
| 条件或局限 | 12 |
| 外部对照 | 2 |

<a id="lean-notes"></a>

## 有 Lean 对应声明的专题

**主命题 Lean**

[N123](#n123) · [N125](#n125) · [N127](#n127) · [N301](#n301) · [N316](#n316) · [N334](#n334) · [N361](#n361) · [N415](#n415) · [N431](#n431) · [N432](#n432) · [N445](#n445)

**Lean 定理的直接推论**

[N311](#n311) · [N314](#n314)

**部分 Lean**

[N005](#n005) · [N011](#n011) · [N014](#n014) · [N017](#n017) · [N025](#n025) · [N029](#n029) · [N030](#n030) · [N124](#n124) · [N129](#n129) · [N245](#n245) · [N288](#n288) · [N305](#n305) · [N308](#n308) · [N318](#n318) · [N327](#n327) · [N335](#n335) · [N359](#n359) · [N364](#n364) · [N382](#n382) · [N393](#n393) · [N394](#n394) · [N402](#n402) · [N416](#n416) · [N422](#n422) · [N442](#n442) · [N443](#n443) · [N444](#n444)

<a id="topics"></a>

## 按主题查找

| 主题 | 篇数 |
| --- | ---: |
| [短圈覆盖与多边形因子](#topic-f) | 35 |
| [小 theta、三端口与三角形展开](#topic-t) | 7 |
| [围长、局部结构与打包](#topic-g) | 42 |
| [扩张、随机游走与精确圈长](#topic-e) | 21 |
| [度数、边数与降阶](#topic-d) | 18 |
| [二部图、投影与奇偶条件](#topic-b) | 11 |
| [奇圈横截点与边界矩阵](#topic-a) | 17 |
| [奇圈、因子与匹配](#topic-o) | 28 |
| [分隔集、叶块与小岸](#topic-k) | 38 |
| [端路、换路与圈长谱](#topic-p) | 45 |
| [两端网络、带权底图与拼接](#topic-n) | 15 |
| [公共枢纽、模板与周期](#topic-u) | 8 |
| [平面图、曲面与亏格](#topic-s) | 20 |
| [树宽、子式与线性排列](#topic-w) | 12 |
| [双圈匹配与排列](#topic-m) | 40 |
| [Hamilton 圈与弦跨度](#topic-h) | 26 |
| [自同构、轨道与传递图](#topic-y) | 19 |
| [标记树、仙人掌与 theta](#topic-r) | 17 |
| [图覆盖、群与单值群](#topic-c) | 35 |
| [直径、距离层与等深树](#topic-l) | 10 |
| [构造、证书与外部结果对照](#topic-x) | 5 |

<a id="topic-f"></a>

## 短圈覆盖与多边形因子

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n003"></a>N003 | [环上二元选择的二次幂长度引理](notes/alternating-hex-lengths.zh.md) | 书面 |
| <a id="n017"></a>N017 | [每条边都在六环上的三正则图](notes/cubic-hexagon-edge-cover.zh.md) | 部分 Lean [06](fidelity.zh.md#f06) |
| <a id="n020"></a>N020 | [二部三正则图中，十环因子的简单收缩商已经足够](notes/decagon-factor-simple-bipartite.zh.md) | 书面 |
| <a id="n021"></a>N021 | [十三点缺口部件的六环边界](notes/defect-thirteen-boundary.zh.md) | 书面与计算 |
| <a id="n022"></a>N022 | [有一个内部二度点的十三点部件可以加入四类粘合](notes/defect-thirteen-ports.zh.md) | 书面与计算 |
| <a id="n023"></a>N023 | [唯一漏边的端点位于三角形时的十三点部件 Q](notes/defect-triangle-core-classification.zh.md) | 书面与计算 |
| <a id="n136"></a>N136 | [一条简单圈上可独立换路的五环数](notes/eg64-five-cycles-spqr.zh.md) | 书面 |
| <a id="n169"></a>N169 | [长圈因子中允许稀疏的未展开点](notes/eg64-long-polygon-factors-with-sparse-unexpanded-vertices.zh.md) | 书面 |
| <a id="n325"></a>N325 | [七环因子收缩成简单图时的无条件证明](notes/heptagon-factor-turns.zh.md) | 书面与计算 |
| <a id="n326"></a>N326 | [每条边在六环上时，三角形和五环不能迫出有界长度的二次幂环](notes/hexagon-cover-odd-core.zh.md) | 书面 |
| <a id="n327"></a>N327 | [三正则图中每条边至少属于两个六环](notes/hexagon-double-cover.zh.md) | 部分 Lean [05](fidelity.zh.md#f05) |
| <a id="n328"></a>N328 | [六环因子的对数长度界](notes/hexagon-factor-logarithmic.zh.md) | 书面 |
| <a id="n331"></a>N331 | [每个顶点都在六环上，最短二次幂环仍可任意长](notes/hexagons-over-a-base.zh.md) | 书面与计算 |
| <a id="n341"></a>N341 | [三正则图中相交五环的分类](notes/intersecting-pentagons.zh.md) | 书面与计算 |
| <a id="n344"></a>N344 | [六环遗漏一条边及桥末端的限制](notes/isolated-hexagon-edge-defects.zh.md) | 书面与计算 |
| <a id="n359"></a>N359 | [沿边任意粘合六环与三条三步路所得图含二次幂环](notes/mixed-hexagon-theta-gluing.zh.md) | 部分 Lean [06](fidelity.zh.md#f06) |
| <a id="n360"></a>N360 | [大小各异的环因子与商图的显式围长界](notes/mixed-polygon-periodic.zh.md) | 书面 |
| <a id="n369"></a>N369 | [九环因子与同一末部件上的四条回边](notes/nonagon-factor-fans.zh.md) | 书面与计算 |
| <a id="n374"></a>N374 | [沿边任意粘合六环、三条三步路及两类细分三棱柱](notes/odd-prism-hexagon-theta-gluing.zh.md) | 书面 |
| <a id="n392"></a>N392 | [三类相交五环部件混合时的二次幂环](notes/pentagon-cluster-aab.zh.md) | 书面与计算 |
| <a id="n393"></a>N393 | [用重新计数的五环转弯处理相交五环](notes/pentagon-cluster-reset.zh.md) | 部分 Lean [04](fidelity.zh.md#f04) |
| <a id="n394"></a>N394 | [五环因子迫出二次幂环](notes/pentagon-factor.zh.md) | 部分 Lean [03](fidelity.zh.md#f03) |
| <a id="n395"></a>N395 | [任意最小度至少三的五环因子图都有二次幂环](notes/pentagon-factor-min-degree.zh.md) | 书面与计算 |
| <a id="n396"></a>N396 | [五环之间的连接路长为二时，两张相邻面的边界](notes/pentagon-two-step-faces.zh.md) | 书面 |
| <a id="n397"></a>N397 | [有重复标号的五环部件怎样提升关联图的环](notes/pentagons-with-a-repeated-port.zh.md) | 书面 |
| <a id="n398"></a>N398 | [两类周期三正则条带必有二次幂环](notes/periodic-strips.zh.md) | 书面 |
| <a id="n403"></a>N403 | [等长环因子所需的商图围长至多按对数增长](notes/polygon-factor-girth.zh.md) | 书面与计算 |
| <a id="n408"></a>N408 | [十二点奇三棱柱的端口谱、两块长度区间和重边闭环](notes/prism-twelve-ports.zh.md) | 书面与计算 |
| <a id="n411"></a>N411 | [把环与 theta 收缩后，商图的围长有统一门槛](notes/quotient-local-cycle-rank.zh.md) | 书面 |
| <a id="n414"></a>N414 | [每边均在六环上的三正则图：每个三角形的唯一棱柱部件](notes/rooted-triangle-hexagon-cores.zh.md) | 书面与计算 |
| <a id="n430"></a>N430 | [每条边有一个六环时的 H/T 分解](notes/single-cover-hexagon-decomposition.zh.md) | 书面与计算 |
| <a id="n436"></a>N436 | [允许五环遗漏顶点时的一条环上密度判据](notes/sparse-pentagon-clusters.zh.md) | 书面与计算 |
| <a id="n437"></a>N437 | [删去短环之后的非回退谱判据](notes/spectral-deletion.zh.md) | 书面与计算 |
| <a id="n446"></a>N446 | [三个普通六环相遇时的十三点局部引理](notes/three-ordinary-hexagons.zh.md) | 书面与计算 |
| <a id="n447"></a>N447 | [三个普通六环的十二边外周：围长至少六时的短外路](notes/three-ordinary-hexagons-girth-six.zh.md) | 书面与计算 |

[返回主题](#topics)

<a id="topic-t"></a>

## 小 theta、三端口与三角形展开

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n052"></a>N052 | [三端部件压缩后，原单点间至少有三条跨团边](notes/eg64-cliques-of-singletons-in-three-port-contractions.zh.md) | 书面 |
| <a id="n058"></a>N058 | [三正则图中三角形收缩后剩下的四圈](notes/eg64-cubic-quotient-squares.zh.md) | 书面 |
| <a id="n139"></a>N139 | [三角形端口图中的长路与有界圈空间](notes/eg64-flexible-triangle-paths-in-expanders.zh.md) | 书面 |
| <a id="n361"></a>N361 | [六点、七点 theta 可以任意混接](notes/mixed-small-theta-factors.zh.md) | 主命题 Lean [51](fidelity.zh.md#f51) [52](fidelity.zh.md#f52) [53](fidelity.zh.md#f53) |
| <a id="n362"></a>N362 | [三类小 theta 混接时的对数长度界](notes/mixed-small-theta-logarithmic.zh.md) | 书面与计算 |
| <a id="n431"></a>N431 | [六点 theta 因子的最短二次幂环长为对数量级](notes/small-theta-logarithmic.zh.md) | 主命题 Lean [55](fidelity.zh.md#f55) [56](fidelity.zh.md#f56) |
| <a id="n445"></a>N445 | [四接口六点 theta 的任意拼接都含二次幂环](notes/theta-124-factor.zh.md) | 主命题 Lean [52](fidelity.zh.md#f52) [55](fidelity.zh.md#f55) |

[返回主题](#topics)

<a id="topic-g"></a>

## 围长、局部结构与打包

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n011"></a>N011 | [无界度数时的短 theta 打包](notes/cactus-theta-packing.zh.md) | 部分 Lean [13](fidelity.zh.md#f13) |
| <a id="n015"></a>N015 | [二度链的长度给出的非回退谱半径下界](notes/core-variational.zh.md) | 书面 |
| <a id="n025"></a>N025 | [从最短环的交段构造指定长度：距离正则图](notes/distance-regular-girth-cycles.zh.md) | 部分 Lean [01](fidelity.zh.md#f01) [02](fidelity.zh.md#f02) |
| <a id="n026"></a>N026 | [奇围长距离正则图的剩余情形](notes/distance-regular-odd-completion.zh.md) | 书面与计算 |
| <a id="n031"></a>N031 | [缺少一个偶长度时，近一个围长的多数非回退路仍是唯一最短路](notes/dyadic-return-port-rigidity.zh.md) | 书面 |
| <a id="n115"></a>N115 | [保持二次幂总长时，短圈之间的闭链](notes/eg64-dyadic-total-cycle-fusions.zh.md) | 书面与计算 |
| <a id="n138"></a>N138 | [固定围长下最短幂圈的长度与边不交打包](notes/eg64-fixed-girth-short-power-packing.zh.md) | 书面 |
| <a id="n309"></a>N309 | [有界最大度与常数平均度亏损下的固定大小 theta](notes/fixed-even-girth-average.zh.md) | 书面 |
| <a id="n310"></a>N310 | [最短偶环很长时，从短奇环长出两端区域](notes/fixed-even-girth-seeds.zh.md) | 书面 |
| <a id="n313"></a>N313 | [固定围长与衰减扩张率下的双端调节器](notes/fixed-girth-adjuster.zh.md) | 书面 |
| <a id="n314"></a>N314 | [有界最大度时，充分大的固定围长足以迫出二次幂环](notes/fixed-girth-bounded-degree.zh.md) | Lean 定理的直接推论 [10](fidelity.zh.md#f10) |
| <a id="n315"></a>N315 | [任意固定多个无界度点下的固定短 theta](notes/fixed-many-high-vertices.zh.md) | 书面 |
| <a id="n316"></a>N316 | [任意最小度三图的固定普通围长门槛](notes/fixed-ordinary-girth-general.zh.md) | 主命题 Lean [10](fidelity.zh.md#f10) [11](fidelity.zh.md#f11) |
| <a id="n317"></a>N317 | [有界最大度的反例必须含固定大小的 theta](notes/fixed-short-theta.zh.md) | 书面 |
| <a id="n318"></a>N318 | [最小度三的反例必须含有线性多个有界大小的点不交 theta](notes/fixed-theta-general.zh.md) | 部分 Lean [12](fidelity.zh.md#f12) [13](fidelity.zh.md#f13) [14](fidelity.zh.md#f14) [15](fidelity.zh.md#f15) [16](fidelity.zh.md#f16) |
| <a id="n334"></a>N334 | [最小度至少 3 且最短偶环长超过双对数](notes/high-even-girth.zh.md) | 主命题 Lean [07](fidelity.zh.md#f07) [08](fidelity.zh.md#f08) |
| <a id="n335"></a>N335 | [允许二度点的高围长图](notes/high-girth-core.zh.md) | 部分 Lean  |
| <a id="n336"></a>N336 | [围长超过双对数时的二次幂环](notes/high-girth-dyadic.zh.md) | 书面 |
| <a id="n337"></a>N337 | [高围长图的偶环长不能由少量剩余类覆盖](notes/high-girth-residue-covers.zh.md) | 书面 |
| <a id="n345"></a>N345 | [三正则图的任意固定重数迭代对数围长界](notes/iterated-girth.zh.md) | 书面 |
| <a id="n347"></a>N347 | [有界度反例中的线性多个定长上界 theta](notes/linear-bounded-theta-packing.zh.md) | 书面 |
| <a id="n348"></a>N348 | [有界核心内偶环长的公因数，以及不预给素数的二素数判定](notes/local-cycle-gcd-and-two-prime-covers.zh.md) | 书面 |
| <a id="n349"></a>N349 | [有界度反例中规模有界、仅少数点缺度的连通子图](notes/local-degree-deficit.zh.md) | 书面 |
| <a id="n350"></a>N350 | [有界最大度的反例含固定大小的四阶完全图细分](notes/local-k4-subdivision.zh.md) | 书面 |
| <a id="n351"></a>N351 | [本原局部自避闭游走的指数增长不能保证同尺度的简单环](notes/locally-simple-primitive-walks.zh.md) | 书面与计算 |
| <a id="n379"></a>N379 | [允许一个顶点的度数任意大](notes/one-unbounded-vertex.zh.md) | 书面 |
| <a id="n417"></a>N417 | [数目任意、彼此远离的无界度点](notes/separated-high-vertices.zh.md) | 书面 |
| <a id="n420"></a>N420 | [有界度反例中有固定大小的可调 theta](notes/short-adjustable-theta.zh.md) | 书面 |
| <a id="n422"></a>N422 | [无界最大度时，双对数长短环也需要线性多个顶点才能击中](notes/short-cycle-vertex-transversal.zh.md) | 部分 Lean [11](fidelity.zh.md#f11) |
| <a id="n423"></a>N423 | [给事先选定的短环同时配上有界长度的外耳](notes/short-ears-for-packed-cycles.zh.md) | 书面 |
| <a id="n425"></a>N425 | [小 theta 的外接端口与长度差为一、二的点不交环段](notes/short-theta-exits.zh.md) | 书面 |
| <a id="n426"></a>N426 | [最短偶环外的小球向环至多伸出两条边](notes/shortest-even-cycle-collar.zh.md) | 书面 |
| <a id="n427"></a>N427 | [两条最短偶环之间的连接路](notes/shortest-even-cycle-links.zh.md) | 书面 |
| <a id="n428"></a>N428 | [两条短环的交段与四个均为奇环的分支三角形](notes/shortest-even-cycle-parity-obstruction.zh.md) | 书面 |
| <a id="n429"></a>N429 | [最短偶环的捷径总量与小尺度环上距离](notes/shortest-even-cycle-shortcut-metric.zh.md) | 书面 |
| <a id="n442"></a>N442 | [定理四的纤维迹估计与简单投影](notes/theorem4-fiber-trace.zh.md) | 部分 Lean [07](fidelity.zh.md#f07) |
| <a id="n443"></a>N443 | [定理 4 的图构造、赋权与回投](notes/theorem4-graph-reductions.zh.md) | 部分 Lean [07](fidelity.zh.md#f07) |
| <a id="n444"></a>N444 | [定理 4.3：从平稳非回退转移得到严格的谱下界](notes/theorem4-stationary-growth.zh.md) | 部分 Lean  |
| <a id="n452"></a>N452 | [有界度高围长反例中的双端调节器](notes/triple-log-adjuster.zh.md) | 书面 |
| <a id="n453"></a>N453 | [有界最大度时的三重对数围长条件](notes/triple-log-girth.zh.md) | 书面 |
| <a id="n454"></a>N454 | [从局部调节器接出一个二次幂长环](notes/triple-log-linkage.zh.md) | 书面 |
| <a id="n456"></a>N456 | [三连通和任意大围长仍可使两个偶环的端口不匹配](notes/two-cycle-port-obstruction.zh.md) | 条件或局限 |

[返回主题](#topics)

<a id="topic-e"></a>

## 扩张、随机游走与精确圈长

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n043"></a>N043 | [二点连通反例中有线性多个边界稀疏的有界点集](notes/eg64-bounded-sparse-shore-packing.zh.md) | 书面 |
| <a id="n118"></a>N118 | [二点连通扩张图删点后的精确偶圈长](notes/eg64-even-cycle-lengths-in-expanders-with-deletions.zh.md) | 书面 |
| <a id="n123"></a>N123 | [用度数矩代替扩张图的最大度界](notes/eg64-expander-degree-moments.zh.md) | 主命题 Lean [59](fidelity.zh.md#f59) |
| <a id="n124"></a>N124 | [扩张图局部极限中的可调圈弧](notes/eg64-expander-escape-arcs.zh.md) | 部分 Lean  |
| <a id="n125"></a>N125 | [二点连通扩张图中的精确偶圈长](notes/eg64-expander-exact-cycles.zh.md) | 主命题 Lean [57](fidelity.zh.md#f57) |
| <a id="n126"></a>N126 | [二点连通扩张图中从对数到线性阶的精确偶圈长](notes/eg64-expander-linear-exact-even-cycles.zh.md) | 书面 |
| <a id="n127"></a>N127 | [依点集大小衰减的扩张率与精确偶圈](notes/eg64-expander-profile-cycles.zh.md) | 主命题 Lean [60](fidelity.zh.md#f60) [61](fidelity.zh.md#f61) |
| <a id="n128"></a>N128 | [稀疏割留下的扩张子图](notes/eg64-expander-sparse-islands.zh.md) | 书面 |
| <a id="n129"></a>N129 | [用三条擦环随机游走闭合出指定偶长圈](notes/eg64-expander-walk-closing.zh.md) | 部分 Lean  |
| <a id="n303"></a>N303 | [无桥扩张图版本与原猜想等价](notes/expander-reduction.zh.md) | 书面 |
| <a id="n304"></a>N304 | [在扩张底图上拼接有界大小的三接口部件](notes/expander-three-ports.zh.md) | 书面 |
| <a id="n311"></a>N311 | [二连通有界度扩张图中的二次幂环](notes/fixed-expansion-blocks.zh.md) | Lean 定理的直接推论 [63](fidelity.zh.md#f63) |
| <a id="n312"></a>N312 | [具有任意固定步长的稀疏可调端口](notes/fixed-gap-switches.zh.md) | 书面 |
| <a id="n404"></a>N404 | [二连通图中一整段精确的偶环长度](notes/polynomial-expansion-cycles.zh.md) | 书面 |
| <a id="n405"></a>N405 | [从点不交短环到同一条环上的可调端口](notes/prescribed-turn-packing.zh.md) | 书面 |
| <a id="n409"></a>N409 | [删点后仍能从端库到达大点集的树](notes/private-terminal-trees.zh.md) | 书面 |
| <a id="n412"></a>N412 | [有界度扩张图中到大端部集合的短不交路](notes/residual-short-linkage.zh.md) | 书面 |
| <a id="n413"></a>N413 | [指定删点后仍保留整段精确偶环长度](notes/robust-expansion-lengths.zh.md) | 书面 |
| <a id="n462"></a>N462 | [无原图距离条件的两个短连接](notes/two-routes-without-separation.zh.md) | 书面 |
| <a id="n464"></a>N464 | [无界度图中的限度选取与投影障碍](notes/unbounded-degree-ports.zh.md) | 条件或局限 |
| <a id="n467"></a>N467 | [有界部件与固定的底图围长](notes/weak-expansion-cycles.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-d"></a>

## 度数、边数与降阶

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n057"></a>N057 | [顶点展开成三度路径后，各种简单圈长的精确期望](notes/eg64-cubic-path-expansions.zh.md) | 书面 |
| <a id="n108"></a>N108 | [三度点分量、围长与高度点数](notes/eg64-degree-three-components-girth.zh.md) | 书面 |
| <a id="n121"></a>N121 | [从相邻三度点得到许多靠近二次幂的偶圈](notes/eg64-even-cycles-from-paired-degree-three-vertices.zh.md) | 书面 |
| <a id="n132"></a>N132 | [三正则展开中有多少条同长圈可以原样收回](notes/eg64-faithful-cubic-packing-and-large-degrees.zh.md) | 书面 |
| <a id="n154"></a>N154 | [高度点的三分之一界与点不交三角形](notes/eg64-high-vertices-and-packed-triangles.zh.md) | 书面与计算 |
| <a id="n155"></a>N155 | [删除高次点后，原邻点附近的 theta 与可调路径](notes/eg64-hub-neighbors-near-cycles.zh.md) | 书面 |
| <a id="n184"></a>N184 | [八步路给出的最大度余量](notes/eg64-maximum-degree-from-eight-step-paths.zh.md) | 书面 |
| <a id="n185"></a>N185 | [无四圈和八圈图的最大度](notes/eg64-maximum-degree-from-four-and-eight.zh.md) | 书面 |
| <a id="n186"></a>N186 | [一般最小反例的边数上界](notes/eg64-minimal-counterexample-edge-density.zh.md) | 书面 |
| <a id="n200"></a>N200 | [无三角形时高度点数取等的五圈](notes/eg64-pentagons-at-the-degree-bound.zh.md) | 书面 |
| <a id="n224"></a>N224 | [根度占比与二连通块的缺度代价](notes/eg64-root-degree-and-block-costs.zh.md) | 书面 |
| <a id="n237"></a>N237 | [最小反例的分隔集和可预先指定匹配的三度生成树](notes/eg64-separator-spanning-tree.zh.md) | 书面 |
| <a id="n240"></a>N240 | [大平均度图中的对数长幂圈](notes/eg64-short-dyadic-cycle-at-large-average-degree.zh.md) | 书面 |
| <a id="n248"></a>N248 | [少量顶点的度数和与幂圈的长度](notes/eg64-small-sets-and-short-power-cycles.zh.md) | 书面 |
| <a id="n251"></a>N251 | [分裂高度点所迫出的圈与圈对](notes/eg64-splitting-a-high-vertex.zh.md) | 书面 |
| <a id="n332"></a>N332 | [高度点承载线性多条边时，反例有线性多个固定长度上界的短环](notes/high-degree-incidences-and-short-cycles.zh.md) | 书面 |
| <a id="n338"></a>N338 | [一个顶点度数过大时的四环或八环](notes/hub-degree-short-cycles.zh.md) | 书面 |
| <a id="n434"></a>N434 | [同时收缩多条边对二次幂附近环长的限制](notes/sparse-contraction-cycles.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-b"></a>

## 二部图、投影与奇偶条件

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n006"></a>N006 | [二部部件的两组边界奇偶条件互为对偶](notes/bipartite-boundary-codes.zh.md) | 书面 |
| <a id="n007"></a>N007 | [二部部件上单一奇因数过滤所需的缺度](notes/bipartite-divisor-deficit.zh.md) | 书面 |
| <a id="n008"></a>N008 | [删点后二部时的度数上界](notes/bipartite-hub-density.zh.md) | 书面 |
| <a id="n039"></a>N039 | [六个二度端口各半时的避点路径](notes/eg64-balanced-six-port-paths.zh.md) | 书面与计算 |
| <a id="n062"></a>N062 | [三正则图中全边二等分的线性缺度](notes/eg64-cubic-uniform-subdivision-barrier.zh.md) | 书面 |
| <a id="n140"></a>N140 | [四个二度点的二部岸：一次投影的精确障碍](notes/eg64-four-defect-projection-rank.zh.md) | 书面 |
| <a id="n286"></a>N286 | [两条同色边时，单侧唯一高度点对另一侧的限制](notes/eg64-two-monochromatic-four-degree.zh.md) | 书面 |
| <a id="n298"></a>N298 | [树宽四双端口岸与二部图的五个低度点](notes/eg64-width-four-two-ports-and-five-bipartite-defects.zh.md) | 书面与计算 |
| <a id="n340"></a>N340 | [二部图里长度为四的倍数的诱导环](notes/induced-4k.zh.md) | 书面与计算 |
| <a id="n342"></a>N342 | [用逆矩阵列间距离限制二部三正则反例](notes/inverse-distance.zh.md) | 书面与计算 |
| <a id="n400"></a>N400 | [Pfaffian 三正则二部图中的四环和八环](notes/pfaffian-cubic-bipartite.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-a"></a>

## 奇圈横截点与边界矩阵

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n027"></a>N027 | [排除十一度奇环横截点与另一个四度点](notes/double-hub-eleven.zh.md) | 书面 |
| <a id="n036"></a>N036 | [三个全邻分量中另外两名割点的度数](notes/eg64-apex-three-shore-factor-parity.zh.md) | 书面 |
| <a id="n301"></a>N301 | [排除仅有一个八度点的奇环横截情形](notes/eight-neighbor-apex.zh.md) | 主命题 Lean [41](fidelity.zh.md#f41) [42](fidelity.zh.md#f42) |
| <a id="n308"></a>N308 | [五个标点的边界矩阵与删点奇偶性](notes/five-boundary-parity.zh.md) | 部分 Lean [42](fidelity.zh.md#f42) |
| <a id="n333"></a>N333 | [奇环横截点两侧的高度点度数乘积](notes/high-degree-products.zh.md) | 书面 |
| <a id="n377"></a>N377 | [单侧高度点的四元泛函分解](notes/one-sided-high-factorization.zh.md) | 书面 |
| <a id="n378"></a>N378 | [同一色类中额外高度点的度数](notes/one-sided-high-neighbors.zh.md) | 书面 |
| <a id="n381"></a>N381 | [两侧额外高度点均为五度时的边界](notes/opposite-five-boundary.zh.md) | 书面 |
| <a id="n382"></a>N382 | [排除两个额外高度点分居两侧且均为五度](notes/opposite-five-exclusion.zh.md) | 部分 Lean [43](fidelity.zh.md#f43) |
| <a id="n383"></a>N383 | [两个额外四度点：可逆普通块下的边界分类](notes/opposite-four-invertible.zh.md) | 书面与计算 |
| <a id="n384"></a>N384 | [两侧额外高度点均为四度时的二阶核阶数界](notes/opposite-four-kernels.zh.md) | 书面 |
| <a id="n385"></a>N385 | [两个额外四度点的二次型标签](notes/opposite-four-quadratic.zh.md) | 书面 |
| <a id="n386"></a>N386 | [四加四配置中奇异普通矩阵的限制](notes/opposite-four-singular.zh.md) | 书面 |
| <a id="n387"></a>N387 | [排除分居两侧的四度点与五度点](notes/opposite-high-four-five.zh.md) | 书面 |
| <a id="n388"></a>N388 | [额外高度点分居两侧时的五度界](notes/opposite-high-pair.zh.md) | 书面 |
| <a id="n415"></a>N415 | [唯一高度点的边界矩阵与三角形标签](notes/schur-label-graph.zh.md) | 主命题 Lean [42](fidelity.zh.md#f42) |
| <a id="n416"></a>N416 | [十二个标点时十环加独立边的必要条件](notes/schur-twelve-boundary.zh.md) | 部分 Lean [42](fidelity.zh.md#f42) |

[返回主题](#topics)

<a id="topic-o"></a>

## 奇圈、因子与匹配

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n029"></a>N029 | [最小度三的图中，环族的总长可以恰为二次幂](notes/dyadic-cycle-packings.zh.md) | 部分 Lean [40](fidelity.zh.md#f40) |
| <a id="n034"></a>N034 | [小亏损圈的分层障碍与六圈、十圈的匹配切换](notes/eg64-alternating-cycle-switches.zh.md) | 书面 |
| <a id="n035"></a>N035 | [正权匹配必须漏掉多少点](notes/eg64-alternating-port-matching.zh.md) | 书面 |
| <a id="n040"></a>N040 | [两种不能由完美匹配提取幂长单圈的情形](notes/eg64-bipartite-matching-dyadic-obstructions.zh.md) | 条件或局限 |
| <a id="n111"></a>N111 | [两个任意远的六圈未必能同时交替](notes/eg64-distant-hexagon-matching.zh.md) | 书面 |
| <a id="n153"></a>N153 | [高循环边连通度下的奇圈打包与横截](notes/eg64-high-cyclic-connectivity-odd-packing.zh.md) | 书面 |
| <a id="n160"></a>N160 | [大尺度同一坏长度带内的任意二因子](notes/eg64-large-same-band-polygon-factors.zh.md) | 书面 |
| <a id="n181"></a>N181 | [幂圈横截集与匹配只漏两点的圈](notes/eg64-matching-defect-cycle-packing.zh.md) | 书面 |
| <a id="n182"></a>N182 | [完美匹配怎样穿过指定五环](notes/eg64-matching-nov29.zh.md) | 书面 |
| <a id="n183"></a>N183 | [三次二部图的完美匹配周期与层宽](notes/eg64-matching-period-width.zh.md) | 书面与计算 |
| <a id="n193"></a>N193 | [四点、五点奇圈横截与可指定的完美匹配](notes/eg64-odd-cycle-transversals-and-perfect-matchings.zh.md) | 书面 |
| <a id="n212"></a>N212 | [坏长度带两端的二因子](notes/eg64-polygon-band-edge-phases.zh.md) | 书面 |
| <a id="n221"></a>N221 | [反复收缩三度三角形的规范分解](notes/eg64-recursive-triangle-contraction.zh.md) | 书面与计算 |
| <a id="n235"></a>N235 | [分开的局部匹配何时能同时延拓](notes/eg64-separated-matching-extensions.zh.md) | 书面 |
| <a id="n276"></a>N276 | [三角形展开图中长度可任意混合的长圈因子](notes/eg64-triangle-factors-without-a-scale-ratio.zh.md) | 书面 |
| <a id="n277"></a>N277 | [三度三角形全部收缩后仍有线性多个不交短圈](notes/eg64-triangle-quotient-short-cycle-packing.zh.md) | 书面 |
| <a id="n329"></a>N329 | [二部三正则图有六环因子时必有二次幂环](notes/hexagon-factor-periodic.zh.md) | 书面 |
| <a id="n330"></a>N330 | [二部三正则图的六边形因子降阶](notes/hexagon-factor-reduction.zh.md) | 书面 |
| <a id="n339"></a>N339 | [极小三正则反例中的独立集邻域](notes/independent-expansion.zh.md) | 书面 |
| <a id="n346"></a>N346 | [沿交替边粘六边形的图](notes/leapfrog-cycles.zh.md) | 书面 |
| <a id="n371"></a>N371 | [生成二因子亏额、超三度与分开奇环的边割](notes/odd-cut-factor-deficiency.zh.md) | 书面 |
| <a id="n372"></a>N372 | [奇环覆盖全部顶点时，单个环能穿过多少部件](notes/odd-factor-circumference.zh.md) | 书面 |
| <a id="n410"></a>N410 | [删点后的二连通块与固定缺度点附近的小侧](notes/pruning-block-separators.zh.md) | 书面 |
| <a id="n421"></a>N421 | [三正则反例必须含有许多短偶环](notes/short-cycle-packing.zh.md) | 书面与计算 |
| <a id="n432"></a>N432 | [任意最小反例的生成二因子与无边相连的奇环](notes/spanning-factors-odd-packing.zh.md) | 主命题 Lean [44](fidelity.zh.md#f44) [45](fidelity.zh.md#f45) [46](fidelity.zh.md#f46) [47](fidelity.zh.md#f47) [48](fidelity.zh.md#f48) [49](fidelity.zh.md#f49) [50](fidelity.zh.md#f50) |
| <a id="n438"></a>N438 | [最小反例的边数和三度顶点](notes/structural.zh.md) | 书面与计算 |
| <a id="n440"></a>N440 | [最小三正则反例一定含有两个顶点不交的奇环](notes/surfaces.zh.md) | 书面与计算 |
| <a id="n458"></a>N458 | [最小反例的两条同色边与删点二因子](notes/two-monochromatic-edges.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-k"></a>

## 分隔集、叶块与小岸

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n010"></a>N010 | [二连通反例中规模有界、割边很少的点集](notes/bounded-shores.zh.md) | 书面 |
| <a id="n055"></a>N055 | [含桥三正则反例的两个指定边判据](notes/eg64-cubic-bridge-two-marked-edge-tests.zh.md) | 书面 |
| <a id="n059"></a>N059 | [二连通三正则反例中的小边割或单圈换路](notes/eg64-cubic-short-theta-routing-obstruction.zh.md) | 书面 |
| <a id="n063"></a>N063 | [割点叶块的三种圈长与二点连通归约](notes/eg64-cut-vertex-leaf-spectra.zh.md) | 书面与计算 |
| <a id="n074"></a>N074 | [三正则图删点后，指定两点或两边的奇偶共圈](notes/eg64-cyclic-connectivity-after-vertex-deletion.zh.md) | 书面 |
| <a id="n079"></a>N079 | [二端口的七、八步路与十二月上旬的公开记录](notes/eg64-dec10-external.zh.md) | 书面与计算 |
| <a id="n090"></a>N090 | [删去任意两点后的每座分量](notes/eg64-dec10-separator-theta-shores.zh.md) | 书面 |
| <a id="n162"></a>N162 | [最小反例叶块的根路、割点与距离层](notes/eg64-leaf-block-root-paths.zh.md) | 书面 |
| <a id="n163"></a>N163 | [割点叶块中的幂长根路、同时指定首尾的限制以及换根](notes/eg64-leaf-root-edge-switches.zh.md) | 书面 |
| <a id="n170"></a>N170 | [无四、八、十六圈的两端网络必有至少十二步的端路](notes/eg64-long-terminal-paths-in-two-ended-networks.zh.md) | 书面与计算 |
| <a id="n189"></a>N189 | [嵌套小边割的森林差层与局部幂圈](notes/eg64-nested-four-cut-forest-layers.zh.md) | 书面与计算 |
| <a id="n213"></a>N213 | [全部底边均可双端剥叶时的团子式与分隔集](notes/eg64-polylogarithmic-shallow-cliques-in-adjustable-networks.zh.md) | 书面 |
| <a id="n217"></a>N217 | [从指定顶点接到奇圈横截点的三度邻点](notes/eg64-prescribed-paths-to-cubic-neighbors-of-an-apex.zh.md) | 书面 |
| <a id="n228"></a>N228 | [割点叶块有至多四种过根圈长时可构造二点连通反例](notes/eg64-rooted-shores-synchronisation.zh.md) | 书面与计算 |
| <a id="n236"></a>N236 | [最小反例的割点集与各分量的接边数](notes/eg64-separator-degrees-and-three-shores.zh.md) | 书面 |
| <a id="n252"></a>N252 | [圈型 SPQR 骨架的一个方向至少有多大](notes/eg64-spqr-series-order.zh.md) | 书面 |
| <a id="n256"></a>N256 | [二点割留下三个分量时的接边与端路长度](notes/eg64-three-components-at-a-two-cut.zh.md) | 书面 |
| <a id="n257"></a>N257 | [二点割处的三连通替换与两岸圈长](notes/eg64-three-connected-replacements-at-a-two-cut.zh.md) | 书面 |
| <a id="n258"></a>N258 | [三边割上一定夹有一个二次幂](notes/eg64-three-cut-dyadic-gap.zh.md) | 书面 |
| <a id="n259"></a>N259 | [无三角形的三边割岸含两个点不交奇圈](notes/eg64-three-cut-odd-core-nov29.zh.md) | 书面与计算 |
| <a id="n260"></a>N260 | [三边匹配割的端路矩阵与循环四边连通封帽](notes/eg64-three-cut-port-matrices.zh.md) | 书面与计算 |
| <a id="n262"></a>N262 | [三边割小岸强制的指定端路与圈长](notes/eg64-three-cut-small-shore-alignment.zh.md) | 书面与计算 |
| <a id="n263"></a>N263 | [三个二度点的岸中两条点不交奇圈](notes/eg64-three-defects-two-odd-cycles.zh.md) | 书面与计算 |
| <a id="n265"></a>N265 | [三个固定外端点间的距离与替换部件的最小阶数](notes/eg64-three-port-cap-order.zh.md) | 书面与计算 |
| <a id="n267"></a>N267 | [三端口小岸的精确端路与混合部件的倍长归约](notes/eg64-three-port-small-shore-doubling.zh.md) | 书面与计算 |
| <a id="n268"></a>N268 | [三边界岸的端路谱给出加权打包上界](notes/eg64-three-shore-cycle-space-packing.zh.md) | 书面与计算 |
| <a id="n281"></a>N281 | [同时避开两个顶点的两条不交奇圈](notes/eg64-two-deleted-vertices-odd-cycle-packing.zh.md) | 书面与计算 |
| <a id="n285"></a>N285 | [叶块根外第二层的端路匹配](notes/eg64-two-layers-at-a-leaf-block.zh.md) | 书面 |
| <a id="n288"></a>N288 | [有割点的极小反例与二极点扩张图](notes/eg64-two-pole-leaf-blocks.zh.md) | 部分 Lean [36](fidelity.zh.md#f36) |
| <a id="n292"></a>N292 | [分隔集内侧的短圈与二端口闭合](notes/eg64-two-separator-nov29.zh.md) | 书面 |
| <a id="n293"></a>N293 | [两个无幂圈的二点连通部件可以在全部接法下失配](notes/eg64-two-shore-spectrum-matching.zh.md) | 条件或局限 |
| <a id="n306"></a>N306 | [一般反例需要线性多个点才能命中全部环](notes/feedback-cycle-packing.zh.md) | 书面与计算 |
| <a id="n307"></a>N307 | [最小反例自身的独立反馈点集](notes/feedback-in-minimal-graphs.zh.md) | 书面 |
| <a id="n319"></a>N319 | [诱导森林上的模二邻接矩阵降阶](notes/forest-adjacency-rank.zh.md) | 书面与计算 |
| <a id="n320"></a>N320 | [沿独立反馈点集作奇偶配对](notes/forest-parity-projection.zh.md) | 书面 |
| <a id="n322"></a>N322 | [可将一般猜想归约到具有独立反馈点集的三列表可着色图](notes/gallai-four-step-reduction.zh.md) | 书面 |
| <a id="n354"></a>N354 | [两点割末端的三连通图和指定边](notes/marked-three-connected-leaves.zh.md) | 书面 |
| <a id="n418"></a>N418 | [最小反例的每个分隔集至多留下一个没有二次幂端路的分量](notes/separator-dyadic-components.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-p"></a>

## 端路、换路与圈长谱

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n028"></a>N028 | [经过同一部件两次时仍能保持单个简单环](notes/double-visit-cycle-switches.zh.md) | 书面 |
| <a id="n030"></a>N030 | [全局最小反例中的二次幂长路径](notes/dyadic-ears.zh.md) | 部分 Lean [24](fidelity.zh.md#f24) [36](fidelity.zh.md#f36) |
| <a id="n032"></a>N032 | [给定入口后，仍能选到两条长度相差一步或两步的同端路](notes/eg64-adjustable-pair-any-number-of-ports.zh.md) | 书面 |
| <a id="n033"></a>N033 | [正比例可调转向迫出对数长幂圈](notes/eg64-adjustable-turns-logarithmic-power.zh.md) | 书面 |
| <a id="n038"></a>N038 | [用一条负圈取得经过许多标点的平衡圈](notes/eg64-balanced-cycle-marked-vertices.zh.md) | 书面 |
| <a id="n042"></a>N042 | [有界端口路长的和集](notes/eg64-bounded-port-sumsets.zh.md) | 书面 |
| <a id="n056"></a>N056 | [指定边上的首次回返与简单圈的桥](notes/eg64-cubic-first-return-and-cycle-bridges.zh.md) | 书面 |
| <a id="n080"></a>N080 | [删去两根后的四个端口与指定首末边](notes/eg64-dec10-four-terminal-paths.zh.md) | 书面 |
| <a id="n085"></a>N085 | [诱导路上每六点可指定一条伸向不同外点的边](notes/eg64-dec10-paths.zh.md) | 书面 |
| <a id="n137"></a>N137 | [五端口部件上可用于精确取长的转向](notes/eg64-five-port-good-transitions.zh.md) | 书面 |
| <a id="n164"></a>N164 | [经过同一段圈弧的枢纽圈长](notes/eg64-lengths-of-apex-cycles-sharing-a-rim-arc.zh.md) | 书面 |
| <a id="n171"></a>N171 | [一个圈上两两交错的桥能占多少位置](notes/eg64-longest-cycle-interlacing-bridges.zh.md) | 书面 |
| <a id="n191"></a>N191 | [把多个非分离带弦圈接到同一简单圈](notes/eg64-nonseparating-unit-theta-routing.zh.md) | 书面 |
| <a id="n197"></a>N197 | [从含指定端点的非二部子图分别取得奇、偶端路](notes/eg64-parities-of-paths-from-an-odd-subgraph.zh.md) | 书面 |
| <a id="n198"></a>N198 | [任意两个指定顶点之间的不同简单路长](notes/eg64-path-lengths-at-any-two-vertices.zh.md) | 书面 |
| <a id="n219"></a>N219 | [圈空间秩尺度上的幂长偶边集必须有多少个分量](notes/eg64-rank-scale-cycle-space-obstruction.zh.md) | 条件或局限 |
| <a id="n225"></a>N225 | [端路长同余迫使线性多个低度点](notes/eg64-root-path-congruence-and-degree-deficit.zh.md) | 书面与计算 |
| <a id="n226"></a>N226 | [最小反例的阶数与一条指定边上的不同圈长数](notes/eg64-rooted-cycle-count-order.zh.md) | 书面 |
| <a id="n227"></a>N227 | [指定端点的近生成路可以保持奇偶逐步缩短](notes/eg64-rooted-path-spectrum-interpolation.zh.md) | 书面 |
| <a id="n229"></a>N229 | [同一简单圈穿过有多条外边的端口部件](notes/eg64-routing-through-distinct-physical-ports.zh.md) | 书面 |
| <a id="n242"></a>N242 | [同时缩短多条两步路所迫出的不同圈](notes/eg64-shortening-many-two-edge-paths.zh.md) | 书面 |
| <a id="n244"></a>N244 | [三端口拼接中一个简单圈能取得的路长](notes/eg64-signed-port-cycle-weights.zh.md) | 书面 |
| <a id="n255"></a>N255 | [两端之间的路长公差与二度点的共邻](notes/eg64-terminal-paths-after-deleting-a-hub.zh.md) | 书面 |
| <a id="n261"></a>N261 | [指定三边割中的两条边时，两种奇偶性的圈长](notes/eg64-three-cut-rooted-parity.zh.md) | 书面 |
| <a id="n266"></a>N266 | [三端部件的模二投影与精确圈长](notes/eg64-three-port-parity-projection.zh.md) | 书面 |
| <a id="n278"></a>N278 | [指定转弯的圈长种数与顶点度数](notes/eg64-turn-spectrum-degree.zh.md) | 书面 |
| <a id="n279"></a>N279 | [同一条简单圈上同时使用多少处换轨](notes/eg64-two-arc-switch-spectrum.zh.md) | 书面 |
| <a id="n302"></a>N302 | [三正则图的偶环长度的最大公因数](notes/even-cycle-divisors.zh.md) | 书面 |
| <a id="n352"></a>N352 | [指定边的端路谱为什么未必落在同一尺度](notes/marked-edge-spectrum-obstructions.zh.md) | 书面 |
| <a id="n355"></a>N355 | [收缩完美匹配能保留哪些二次幂环](notes/matching-contraction-cycles.zh.md) | 书面与计算 |
| <a id="n363"></a>N363 | [任意混合双接口部件的完整算术判定](notes/mixed-two-poles.zh.md) | 书面 |
| <a id="n364"></a>N364 | [同一条边上的两个近二次幂偶环](notes/near-dyadic-even-returns.zh.md) | 部分 Lean [33](fidelity.zh.md#f33) [34](fidelity.zh.md#f34) |
| <a id="n365"></a>N365 | [同一尺度的四种返回环和转接后的长度障碍](notes/near-dyadic-switching-obstruction.zh.md) | 条件或局限 |
| <a id="n366"></a>N366 | [极大外桥、所有端口的幂长路与指定奇环的长度](notes/near-power-odd-cycle-bridges.zh.md) | 书面 |
| <a id="n375"></a>N375 | [用一条回程轨把固定奇步长调到二次幂](notes/odd-step-return-rail.zh.md) | 书面 |
| <a id="n399"></a>N399 | [三连通图中短环的可用端口](notes/peripheral-cycle-ports.zh.md) | 书面 |
| <a id="n406"></a>N406 | [用多个奇素数覆盖偶环长的限制](notes/prime-cycle-covers.zh.md) | 书面 |
| <a id="n419"></a>N419 | [串联路径的同余判据必须检查当前尺度](notes/serial-scale.zh.md) | 条件或局限 |
| <a id="n433"></a>N433 | [稀疏的两端口调节边怎样接到同一个简单环上](notes/sparse-adjustable-edges.zh.md) | 书面 |
| <a id="n435"></a>N435 | [只在正比例位置提供一对可调端口](notes/sparse-cycle-adjusters.zh.md) | 书面 |
| <a id="n441"></a>N441 | [双接口投影的根路与删点后的三个路长集合](notes/terminal-deletion-spectra.zh.md) | 书面 |
| <a id="n448"></a>N448 | [三接口替换中的连续偶环长与奇素因子覆盖](notes/three-pole-prime-covers.zh.md) | 书面 |
| <a id="n465"></a>N465 | [最大度无界时，点不交简单环也能凑成二次幂总长](notes/vertex-disjoint-dyadic-total.zh.md) | 书面 |
| <a id="n468"></a>N468 | [细分图中哪些长度能精确提升](notes/weighted-subdivisions.zh.md) | 书面 |
| <a id="n469"></a>N469 | [一条简单环同时穿越多项式多个有界 theta](notes/weighted-theta-splits.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-n"></a>

## 两端网络、带权底图与拼接

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n054"></a>N054 | [最长端路恰为最短端路两倍加一时的分解](notes/eg64-critical-two-terminal-networks.zh.md) | 书面与计算 |
| <a id="n097"></a>N097 | [二连通临界网络的两根不能构成二点割](notes/eg64-dec10-terminal.zh.md) | 书面 |
| <a id="n098"></a>N098 | [两端路的长度差怎样限制短圈与围长](notes/eg64-dec10-terminal-girth.zh.md) | 书面 |
| <a id="n109"></a>N109 | [高平均度图中可调转向的短幂圈](notes/eg64-dense-graphs-with-turn-intervals.zh.md) | 书面 |
| <a id="n135"></a>N135 | [周期双轨的有限闭合与幂圈](notes/eg64-finite-two-rail-cycle-spectrum.zh.md) | 书面 |
| <a id="n142"></a>N142 | [临界端路谱的两端缺口](notes/eg64-fringes-of-a-critical-two-terminal-network.zh.md) | 条件或局限 |
| <a id="n157"></a>N157 | [四阶完全图细分中两端路径的公差](notes/eg64-k4-subdivision-terminal-congruences.zh.md) | 书面 |
| <a id="n188"></a>N188 | [带权 $K_4$ 的七个圈需要多少伸长](notes/eg64-multiplicative-gaps-in-the-seven-k4-cycles.zh.md) | 书面 |
| <a id="n223"></a>N223 | [用次三正则部件替代四度点时的端路障碍](notes/eg64-rigidity-of-a-cubic-vertex-replacement.zh.md) | 条件或局限 |
| <a id="n243"></a>N243 | [底圈分数与七点部件密度的极限](notes/eg64-signed-density-butterfly.zh.md) | 书面 |
| <a id="n249"></a>N249 | [小双接口部件的四种路径长度](notes/eg64-small-terminal-blocks.zh.md) | 书面 |
| <a id="n254"></a>N254 | [六条两端支链中的一条可伸长到二次幂的圈](notes/eg64-stretching-the-seven-cycles-of-k4.zh.md) | 书面 |
| <a id="n289"></a>N289 | [两端口部件串联以后多走一步的检验](notes/eg64-two-pole-subdivided-ring.zh.md) | 书面 |
| <a id="n460"></a>N460 | [混合双接口圆环的边连通度与循环边割](notes/two-pole-ring-cuts.zh.md) | 书面与计算 |
| <a id="n461"></a>N461 | [双接口部件与一个八顶点构造的核查](notes/two-poles.zh.md) | 书面与计算 |

[返回主题](#topics)

<a id="topic-u"></a>

## 公共枢纽、模板与周期

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n013"></a>N013 | [将多个二度接口接到同一点的路径判据](notes/common-hub-ports.zh.md) | 书面 |
| <a id="n113"></a>N113 | [沿指定分支走两步所取得的幂长枢纽路](notes/eg64-dyadic-hub-paths-from-two-steps-on-a-branch.zh.md) | 书面 |
| <a id="n114"></a>N114 | [有限模板核心中的二度链](notes/eg64-dyadic-hub-paths-in-template-cores.zh.md) | 书面 |
| <a id="n192"></a>N192 | [相邻挂枝和任意份双端部件的长度检验能否排除所有周期](notes/eg64-numerical-limits-of-hub-branch-closures.zh.md) | 条件或局限 |
| <a id="n202"></a>N202 | [周期十六的四座四步挂枝](notes/eg64-period-sixteen-four-hanging-branches.zh.md) | 书面与计算 |
| <a id="n203"></a>N203 | [周期十六时两种并联三步路的封口](notes/eg64-period-sixteen-two-six-cycle-patterns.zh.md) | 条件或局限 |
| <a id="n215"></a>N215 | [公共枢纽与有限部件的树状展开](notes/eg64-power-cycles-over-a-tree-of-finite-pieces.zh.md) | 书面 |
| <a id="n296"></a>N296 | [同一枢纽的不同幂长接路如何闭合](notes/eg64-two-spoke-lengths.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-s"></a>

## 平面图、曲面与亏格

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n053"></a>N053 | [闭曲面上的可收缩圈长区间与部分三角形展开](notes/eg64-contractible-cycle-lengths-in-cubic-surface-maps.zh.md) | 书面 |
| <a id="n131"></a>N131 | [两个匹配圈在曲面上的四圈与八圈](notes/eg64-facial-cycle-permutation.zh.md) | 书面 |
| <a id="n166"></a>N166 | [三连通三正则平面图中长圈覆盖的上界](notes/eg64-long-cycle-packing-obstruction.zh.md) | 书面与计算 |
| <a id="n167"></a>N167 | [大部分顶点位于长圈时的亏格与子式](notes/eg64-long-cycle-systems-on-surfaces.zh.md) | 书面 |
| <a id="n195"></a>N195 | [一处交叉的三正则图](notes/eg64-one-crossing.zh.md) | 书面 |
| <a id="n208"></a>N208 | [一般反例的二部生成子图：边数、欧拉亏格与降阶](notes/eg64-planar-bipartite-spanning-deficit.zh.md) | 书面与计算 |
| <a id="n209"></a>N209 | [平面图中唯一六度点的三个拆分](notes/eg64-planar-six-degree.zh.md) | 书面与计算 |
| <a id="n210"></a>N210 | [唯一六度点不能同时属于三个三角形](notes/eg64-planar-three-triangles.zh.md) | 书面与计算 |
| <a id="n211"></a>N211 | [平面三正则图删去相邻两点后的圈长区间](notes/eg64-plane-cubic-cycle-interval-after-deleting-an-edge-pair.zh.md) | 书面 |
| <a id="n218"></a>N218 | [射影平面二部图的七净缺度与四、八、十六圈](notes/eg64-projective-bipartite-six-deficit.zh.md) | 书面与计算 |
| <a id="n238"></a>N238 | [七度点的四端口判据](notes/eg64-seven-hub-four-ports.zh.md) | 书面 |
| <a id="n241"></a>N241 | [三正则曲面图中三圈、五圈与短幂圈的打包](notes/eg64-short-odd-cycles-on-surfaces.zh.md) | 书面与计算 |
| <a id="n245"></a>N245 | [平面图中唯一六度点的幂长圈](notes/eg64-six-hub-theorem.zh.md) | 部分 Lean [66](fidelity.zh.md#f66) [67](fidelity.zh.md#f67) [68](fidelity.zh.md#f68) [69](fidelity.zh.md#f69) [70](fidelity.zh.md#f70) [71](fidelity.zh.md#f71) [72](fidelity.zh.md#f72) [73](fidelity.zh.md#f73) [79](fidelity.zh.md#f79) |
| <a id="n246"></a>N246 | [删去六圈后的路径配对与补全圈](notes/eg64-six-ports-nov29.zh.md) | 书面与计算 |
| <a id="n247"></a>N247 | [平衡六端口岸的小阶分类](notes/eg64-small-balanced-six-port-shores.zh.md) | 书面与计算 |
| <a id="n275"></a>N275 | [三角形覆盖率、五圈之间的接线与短坏圈的维数](notes/eg64-triangle-coverage-and-pentagon-quotient.zh.md) | 书面与计算 |
| <a id="n401"></a>N401 | [2026 年 11 月的平面图论文与 HEG 搜索结果](notes/planar-and-heg-comparisons.zh.md) | 外部对照 |
| <a id="n402"></a>N402 | [平面图中少数超额度数的消去](notes/planar-cubic-completions.zh.md) | 部分 Lean [71](fidelity.zh.md#f71) [72](fidelity.zh.md#f72) [73](fidelity.zh.md#f73) [79](fidelity.zh.md#f79) |
| <a id="n424"></a>N424 | [面长至多九的三正则图](notes/short-face-maps.zh.md) | 书面与计算 |
| <a id="n439"></a>N439 | [欧拉亏格至多 2 的图](notes/surface-girth.zh.md) | 书面与计算 |

[返回主题](#topics)

<a id="topic-w"></a>

## 树宽、子式与线性排列

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n004"></a>N004 | [删去一个顶点后外平面的图中必有四环或八环](notes/apex-outerplane-eight.zh.md) | 书面 |
| <a id="n005"></a>N005 | [删去一点后树宽至多二，必有四环或八环](notes/apex-partial-two-tree.zh.md) | 部分 Lean [17](fidelity.zh.md#f17) |
| <a id="n239"></a>N239 | [可调转向与小半径子式的边数](notes/eg64-shallow-minors-and-adjustable-turns.zh.md) | 书面 |
| <a id="n273"></a>N273 | [诱导圈的树形商与端口树宽](notes/eg64-tree-of-cycle-ports.zh.md) | 书面 |
| <a id="n274"></a>N274 | [树宽与收缩三角形以外的长路](notes/eg64-treewidth-and-paths-outside-contracted-triangles.zh.md) | 书面 |
| <a id="n353"></a>N353 | [带标点的部分 2 树中，低度例外的线性下界](notes/marked-partial-two-tree-stability.zh.md) | 书面与计算 |
| <a id="n390"></a>N390 | [每个固定诱导路上限的搜索都会终止](notes/p-free-termination.zh.md) | 书面 |
| <a id="n391"></a>N391 | [路径宽至多 4 时强制出现 4、8 或 16 环](notes/pathwidth-four.zh.md) | 书面与计算 |
| <a id="n450"></a>N450 | [树宽三的三个二度点与中位袋](notes/treewidth-degree-three-apex.zh.md) | 书面与计算 |
| <a id="n451"></a>N451 | [小分隔集、树宽与二次幂环](notes/treewidth-three.zh.md) | 书面与计算 |
| <a id="n457"></a>N457 | [删去两个点后路径宽至多二时的四环或八环](notes/two-deletions-pathwidth-two.zh.md) | 书面与计算 |
| <a id="n463"></a>N463 | [奇模剩余类覆盖环长时，两点割分解的树宽上界](notes/two-separators-modular-treewidth.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-m"></a>

## 双圈匹配与排列

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n009"></a>N009 | [有界偏移的双轨边覆盖与幂圈](notes/bounded-offset-bipartite-edge-cover.zh.md) | 书面 |
| <a id="n018"></a>N018 | [两个等长环用任意完美匹配相连](notes/cycle-permutation.zh.md) | 书面与计算 |
| <a id="n037"></a>N037 | [双圈匹配的伙伴轨道在两侧同时有正密度](notes/eg64-asymmetric-partner-densities.zh.md) | 书面 |
| <a id="n044"></a>N044 | [纯不可求长排列支集的两匹配边基圈长度间隙](notes/eg64-cantor-permuton-two-rung-gap.zh.md) | 书面 |
| <a id="n064"></a>N064 | [相位支撑含开集时的幂圈](notes/eg64-cycle-matchings-open-phase-support.zh.md) | 书面 |
| <a id="n065"></a>N065 | [有限多个任意移动的强频率仍迫出幂圈](notes/eg64-cycle-matchings-with-finitely-many-large-frequencies.zh.md) | 书面 |
| <a id="n066"></a>N066 | [一个方向的位移矩与匹配图的精确圈长](notes/eg64-cycle-matchings-with-one-displacement-moment.zh.md) | 书面 |
| <a id="n067"></a>N067 | [双轨匹配的强频率平方和与纤维上的精确长度](notes/eg64-cycle-matchings-with-square-summable-peaks.zh.md) | 书面 |
| <a id="n068"></a>N068 | [有界二次能量下，可和的强频率不能阻止幂圈](notes/eg64-cycle-matchings-with-summable-frequency-peaks.zh.md) | 书面 |
| <a id="n069"></a>N069 | [广义算术级数盒给出的双圈匹配](notes/eg64-cycle-permutation-progression-boxes.zh.md) | 书面 |
| <a id="n070"></a>N070 | [非仿射双圈匹配中，较大的幂圈可被迫使用线性多条匹配边](notes/eg64-cycle-permutation-rung-obstruction.zh.md) | 书面与计算 |
| <a id="n071"></a>N071 | [有限条模直线覆盖的双圈匹配](notes/eg64-cycle-permutations-covered-by-modular-lines.zh.md) | 书面 |
| <a id="n072"></a>N072 | [匹配图像具有小倍增的双圈](notes/eg64-cycle-permutations-with-small-doubling.zh.md) | 书面 |
| <a id="n082"></a>N082 | [双层图中的两条相邻边与短幂圈](notes/eg64-dec10-local-squares.zh.md) | 书面 |
| <a id="n086"></a>N086 | [三正则图沿二因子的四个连续交换点](notes/eg64-dec10-projection.zh.md) | 书面与计算 |
| <a id="n112"></a>N112 | [分散的双圈匹配中任意固定步长的换路](notes/eg64-distributed-matching-fixed-switch.zh.md) | 书面 |
| <a id="n116"></a>N116 | [双圈匹配的全部加性能量与远弦的排列图样](notes/eg64-energy-of-the-entire-cycle-matching.zh.md) | 书面 |
| <a id="n130"></a>N130 | [半圈附近所有连续段都映成独立集时的八圈打包](notes/eg64-extremal-half-interval-matchings.zh.md) | 书面 |
| <a id="n133"></a>N133 | [两组匹配路径上的割与幂长简单圈](notes/eg64-families-of-cuts-along-matched-paths.zh.md) | 书面 |
| <a id="n141"></a>N141 | [近最小加性能量的双圈匹配含四横边长圈](notes/eg64-four-rung-cycles-at-low-energy.zh.md) | 书面 |
| <a id="n156"></a>N156 | [分散匹配中短圈必须回到哪一段底圈](notes/eg64-intermediate-distances-on-short-cycles.zh.md) | 书面 |
| <a id="n168"></a>N168 | [两条长弧间有正比例同序匹配边时的对数长幂圈](notes/eg64-long-monotone-submatchings.zh.md) | 书面 |
| <a id="n175"></a>N175 | [双圈匹配潜在反例中的低加性能量子集](notes/eg64-low-energy-subsets-of-cycle-permutation-matchings.zh.md) | 书面 |
| <a id="n176"></a>N176 | [每种跨度至多出现六次，两根弦仍不能闭出幂圈](notes/eg64-low-multiplicity-chord-obstruction.zh.md) | 书面与计算 |
| <a id="n177"></a>N177 | [双圈匹配在任一增长窗长上的段数](notes/eg64-low-run-intervals-at-growing-scales.zh.md) | 书面 |
| <a id="n187"></a>N187 | [分式线性匹配中只用两条匹配边的圈长](notes/eg64-mobius-two-rung-lengths.zh.md) | 书面 |
| <a id="n199"></a>N199 | [分散的双圈匹配与五圈调长](notes/eg64-pentagons-and-distributed-matching.zh.md) | 书面 |
| <a id="n206"></a>N206 | [幂圈反例中两段圆弧之间的匹配次序](notes/eg64-permutation-pattern-minors.zh.md) | 书面 |
| <a id="n207"></a>N207 | [任意双圈匹配的排列支集与短圈位置](notes/eg64-permuton-support-and-short-switches.zh.md) | 书面 |
| <a id="n214"></a>N214 | [素数长度的双圈与置换多项式](notes/eg64-polynomial-cycle-permutations.zh.md) | 书面 |
| <a id="n220"></a>N220 | [两条匹配边实现指定圈长](notes/eg64-rational-two-rung-lengths.zh.md) | 书面 |
| <a id="n230"></a>N230 | [双圈匹配中点集的段数与精确圈长](notes/eg64-run-counts-and-expansion-in-cycle-permutations.zh.md) | 书面 |
| <a id="n233"></a>N233 | [半圈的匹配伙伴分成多少段](notes/eg64-semicircle-matching-runs.zh.md) | 书面 |
| <a id="n234"></a>N234 | [匹配原像为单段的半圈切口](notes/eg64-semicircle-one-run.zh.md) | 书面与计算 |
| <a id="n270"></a>N270 | [两圈匹配中相邻伙伴距离的紧性](notes/eg64-tight-successor-steps.zh.md) | 书面 |
| <a id="n272"></a>N272 | [平移后仍是轨路的双圈匹配窗口](notes/eg64-translations-of-cycle-matching-windows.zh.md) | 书面 |
| <a id="n290"></a>N290 | [每格两轨步数可不同的双轨覆盖定理](notes/eg64-two-rails-with-unequal-cell-lengths.zh.md) | 书面 |
| <a id="n291"></a>N291 | [双圈匹配中的位移等差链与近幂阶数](notes/eg64-two-rung-powers-from-displacement-chains.zh.md) | 书面 |
| <a id="n295"></a>N295 | [双圈匹配中两种主要跨度迫出的短幂圈](notes/eg64-two-spans-in-cycle-matchings.zh.md) | 书面与计算 |
| <a id="n300"></a>N300 | [匹配所接轨道的零密度](notes/eg64-zero-density-neighbour-rails.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-h"></a>

## Hamilton 圈与弦跨度

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n073"></a>N073 | [圈外三叶星的附点次序与精确幂圈](notes/eg64-cycle-tripod-shapes.zh.md) | 书面与计算 |
| <a id="n092"></a>N092 | [二因子上的匹配位移与同跨度弦的密度](notes/eg64-dec10-span-density.zh.md) | 书面与计算 |
| <a id="n093"></a>N093 | [单跨度三分之二上界的取等和长跨度的严格改进](notes/eg64-dec10-span-equality.zh.md) | 书面与计算 |
| <a id="n094"></a>N094 | [偶圈上跨度为五的弦与连续偶圈长](notes/eg64-dec10-span-five.zh.md) | 书面与计算 |
| <a id="n095"></a>N095 | [任意偶圈上需要多少条跨度五的弦：精确门槛](notes/eg64-dec10-span-five-exact.zh.md) | 书面 |
| <a id="n096"></a>N096 | [偶圈上跨度五的指定弦覆盖一半顶点时必有幂圈](notes/eg64-dec10-span-five-half.zh.md) | 书面 |
| <a id="n110"></a>N110 | [圈上旋转与反射两类弦的频率](notes/eg64-dihedral-chord-entropy.zh.md) | 书面 |
| <a id="n117"></a>N117 | [偶圈上所选弦的跨度熵必须增长](notes/eg64-even-cycle-chord-span-entropy.zh.md) | 书面与计算 |
| <a id="n119"></a>N119 | [长偶圈上任意固定种数的弦跨度都漏掉正比例的顶点](notes/eg64-even-cycle-span-cover.zh.md) | 书面与计算 |
| <a id="n120"></a>N120 | [偶圈上最短弦跨度的紧性](notes/eg64-even-cycle-tight-numeric-spans.zh.md) | 书面与计算 |
| <a id="n122"></a>N122 | [交错的宏观弦与保持偶长的半阶缩圈](notes/eg64-even-surplus-from-crossing-support.zh.md) | 书面与计算 |
| <a id="n143"></a>N143 | [测地路的省点数与大跨度弦的尾界](notes/eg64-geodesic-savings-and-chord-tails.zh.md) | 书面 |
| <a id="n144"></a>N144 | [保留多段指定弧的半阶缩圈与有界跨度弦](notes/eg64-hamiltonian-bounded-span-reservoir.zh.md) | 书面与计算 |
| <a id="n145"></a>N145 | [一个偶圈上由小倍增集合覆盖的匹配弦](notes/eg64-hamiltonian-chord-matchings-with-small-doubling.zh.md) | 书面与计算 |
| <a id="n146"></a>N146 | [Hamilton 圈上连续顶点的弦跨度](notes/eg64-hamiltonian-chord-spans.zh.md) | 书面与计算 |
| <a id="n147"></a>N147 | [Hamilton 圈上有限种长弦的局部限制](notes/eg64-hamiltonian-finitely-many-spans.zh.md) | 书面 |
| <a id="n148"></a>N148 | [有界种跨度时，第二小的跨度也有上界](notes/eg64-hamiltonian-second-small-span.zh.md) | 书面 |
| <a id="n149"></a>N149 | [偶阶 Hamilton 图中须有多少点只接长弦](notes/eg64-hamiltonian-short-chord-density.zh.md) | 书面与计算 |
| <a id="n150"></a>N150 | [Hamilton 补匹配只有三种跨度时，反例的阶有上界](notes/eg64-hamiltonian-three-span-bound.zh.md) | 书面与计算 |
| <a id="n151"></a>N151 | [圆弧间的匹配近乎均匀仍不能用两根弦得到幂圈](notes/eg64-hamiltonian-two-chord-discrepancy.zh.md) | 条件或局限 |
| <a id="n152"></a>N152 | [两种任意匹配弦跨度的 Hamilton 三正则图](notes/eg64-hamiltonian-two-spans.zh.md) | 书面与计算 |
| <a id="n172"></a>N172 | [最长偶圈上同跨度的二步外耳](notes/eg64-longest-even-cycle-common-ear-span.zh.md) | 书面 |
| <a id="n173"></a>N173 | [最长偶圈的外部附点与短耳](notes/eg64-longest-even-cycle-external-ears.zh.md) | 书面 |
| <a id="n174"></a>N174 | [最长偶圈的桥数与短外耳打包的三分之二次界](notes/eg64-longest-even-cycle-ordered-bridges.zh.md) | 书面 |
| <a id="n194"></a>N194 | [奇长 Hamilton 圈上的局部二部区段与双轨分隔](notes/eg64-odd-hamiltonian-local-strips.zh.md) | 书面 |
| <a id="n294"></a>N294 | [指定两种跨度的弦至多能覆盖多少圈点](notes/eg64-two-span-chord-cover.zh.md) | 书面与计算 |

[返回主题](#topics)

<a id="topic-y"></a>

## 自同构、轨道与传递图

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n041"></a>N041 | [两个色类分别传递的二部图](notes/eg64-bipartition-transitive.zh.md) | 书面 |
| <a id="n081"></a>N081 | [二群作用下最大轨道组成的分量](notes/eg64-dec10-largest-orbits.zh.md) | 书面与计算 |
| <a id="n089"></a>N089 | [最小反例的分隔集稳定子与二群作用](notes/eg64-dec10-separator-symmetry.zh.md) | 书面 |
| <a id="n099"></a>N099 | [二群作用下的三个顶点轨道](notes/eg64-dec10-two-group-orbit-cycles.zh.md) | 书面 |
| <a id="n134"></a>N134 | [有界顶点轨道数反例的环状分解](notes/eg64-few-orbits-cyclic-layout.zh.md) | 书面 |
| <a id="n196"></a>N196 | [一端多项式增长顶点传递图包含所有充分大的偶圈长](notes/eg64-one-ended-periodic-axis.zh.md) | 书面 |
| <a id="n231"></a>N231 | [任意大阶反例的置换表示需要无界点稳定子](notes/eg64-schreier-stabilizers.zh.md) | 书面 |
| <a id="n253"></a>N253 | [双端局部极限的幂长圈与三正则图的线性排列](notes/eg64-stationary-two-ended-graphs.zh.md) | 书面 |
| <a id="n271"></a>N271 | [充分大的点传递图和边传递图中的二次幂圈](notes/eg64-transitive-finite-counterexamples.zh.md) | 书面 |
| <a id="n282"></a>N282 | [两侧分别传递的双端三次二部图](notes/eg64-two-ended-bipart-transitive.zh.md) | 书面 |
| <a id="n283"></a>N283 | [端分隔数至少三的双端周期图有幂圈](notes/eg64-two-ended-periodic-general.zh.md) | 书面 |
| <a id="n284"></a>N284 | [双端顶点传递图中的二次幂长简单圈](notes/eg64-two-ended-transitive.zh.md) | 书面 |
| <a id="n287"></a>N287 | [双端图的两个顶点轨道：最小端割与不等大的有限纤维](notes/eg64-two-orbit-end-fibers.zh.md) | 书面与计算 |
| <a id="n297"></a>N297 | [充分大的两顶点轨道图含二次幂长简单圈](notes/eg64-two-vertex-orbits.zh.md) | 书面与计算 |
| <a id="n299"></a>N299 | [双端周期图的二点截面给出精确圈长判据](notes/eg64-width-two-cycle-spectrum.zh.md) | 书面与计算 |
| <a id="n407"></a>N407 | [素数幂阶顶点传递图的二次幂长环](notes/prime-power-transitive.zh.md) | 书面 |
| <a id="n449"></a>N449 | [任意顶点传递反例的直径与正规轨道](notes/transitive-growth-obstruction.zh.md) | 书面 |
| <a id="n459"></a>N459 | [具有两个半正则轨道的图](notes/two-orbit-groups.zh.md) | 书面 |
| <a id="n466"></a>N466 | [阶数为两倍素数幂的三正则顶点传递图](notes/vertex-transitive-twice-prime-power.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-r"></a>

## 标记树、仙人掌与 theta

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n075"></a>N075 | [仙人掌终端三角形不一定能用标记树枝替换](notes/eg64-dec10-cactus-terminal-triangle.zh.md) | 书面 |
| <a id="n077"></a>N077 | [仙人掌中的奇数终块](notes/eg64-dec10-decorated-odd-terminal-cycles.zh.md) | 书面与计算 |
| <a id="n084"></a>N084 | [奇臂 θ 图中的挂树高度](notes/eg64-dec10-odd-theta-branches.zh.md) | 书面与计算 |
| <a id="n088"></a>N088 | [仙人掌递归谱表的独立核查](notes/eg64-dec10-recursive-cactus-audit.zh.md) | 书面与计算 |
| <a id="n091"></a>N091 | [短臂 θ 图中的标记奇偶性](notes/eg64-dec10-short-theta.zh.md) | 书面与计算 |
| <a id="n100"></a>N100 | [仙人掌上的两类标记](notes/eg64-dec10-two-mark-all-cacti.zh.md) | 书面与计算 |
| <a id="n101"></a>N101 | [仙人掌上的两类标记与圈长的奇因子](notes/eg64-dec10-two-mark-cactus.zh.md) | 书面与计算 |
| <a id="n102"></a>N102 | [一个中心圈和任意多座终端圈](notes/eg64-dec10-two-mark-end-cycles.zh.md) | 书面与计算 |
| <a id="n103"></a>N103 | [三条臂均长至少四的 θ 图](notes/eg64-dec10-two-mark-theta.zh.md) | 书面与计算 |
| <a id="n104"></a>N104 | [树上两类标记之间的距离](notes/eg64-dec10-two-mark-tree.zh.md) | 书面 |
| <a id="n105"></a>N105 | [两类标记与只有一个圈的图](notes/eg64-dec10-two-mark-unicycle.zh.md) | 书面与计算 |
| <a id="n107"></a>N107 | [两个三角形用一条路连接时的标记禁路](notes/eg64-dec10-two-triangle-ends.zh.md) | 书面 |
| <a id="n178"></a>N178 | [同一枢纽所接的 1–3 树叶](notes/eg64-marked-leaves-one-hub.zh.md) | 书面 |
| <a id="n179"></a>N179 | [叶匹配连接的两片二叉森林](notes/eg64-matched-binary-forests.zh.md) | 书面 |
| <a id="n180"></a>N180 | [任意叶匹配的两棵二叉树上指定边的幂圈](notes/eg64-matched-binary-trees.zh.md) | 书面 |
| <a id="n269"></a>N269 | [三棵树连接三端口部件时的全部圈长](notes/eg64-three-trees-terminal-cycles.zh.md) | 书面 |
| <a id="n373"></a>N373 | [从同父两叶构造长为围长加一的两倍的环](notes/odd-girth-sibling-paths.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-c"></a>

## 图覆盖、群与单值群

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n001"></a>N001 | [全阿贝尔覆盖中的四倍数长环](notes/abelian-covers.zh.md) | 书面 |
| <a id="n002"></a>N002 | [任意阿贝尔覆盖的二次幂环证书](notes/abelian-quotients.zh.md) | 书面与计算 |
| <a id="n012"></a>N012 | [用不相交的两步路提升 Cayley 图中的环](notes/cayley-two-step.zh.md) | 书面 |
| <a id="n045"></a>N045 | [三步幂零单值群：三个匹配标签在阿贝尔商中互异](notes/eg64-class-three-distinct-small-abelian.zh.md) | 书面与计算 |
| <a id="n046"></a>N046 | [三步幂零单值群的大阿贝尔商中至多六十四步的幂圈](notes/eg64-class-three-large-abelian-handcuff.zh.md) | 书面 |
| <a id="n047"></a>N047 | [三步幂零单值群的三正则二部图满足 Erdős–Gyárfás 猜想](notes/eg64-class-three-matching-monodromy.zh.md) | 书面与计算 |
| <a id="n048"></a>N048 | [三步幂零单值群的重复阿贝尔标签](notes/eg64-class-three-repeated-labels.zh.md) | 书面与计算 |
| <a id="n049"></a>N049 | [三步幂零单值群的小阶重标签商](notes/eg64-class-three-small-repeated.zh.md) | 书面与计算 |
| <a id="n050"></a>N050 | [二步幂零单值群的大阿贝尔商给出十六圈](notes/eg64-class-two-large-abelian-handcuff.zh.md) | 书面与计算 |
| <a id="n051"></a>N051 | [三匹配图的二步幂零单值群](notes/eg64-class-two-matching-monodromy.zh.md) | 书面与计算 |
| <a id="n078"></a>N078 | [细分边中点带翻转边的二重覆盖](notes/eg64-dec10-double-cover-midpoints.zh.md) | 书面 |
| <a id="n158"></a>N158 | [充分大的有限双 Cayley 图含二次幂长简单圈](notes/eg64-large-bicayley.zh.md) | 书面与计算 |
| <a id="n159"></a>N159 | [任意固定幂零类与大素因子的三匹配图](notes/eg64-large-prime-matching-monodromy.zh.md) | 书面 |
| <a id="n161"></a>N161 | [两个叶块的二张覆盖与幂圈](notes/eg64-leaf-block-double-covers.zh.md) | 书面 |
| <a id="n165"></a>N165 | [三匹配反例中共同固定许多点的置换字](notes/eg64-local-stabilizers.zh.md) | 书面 |
| <a id="n190"></a>N190 | [有界幂零类覆盖的判定算法](notes/eg64-nilpotent-monodromy-decision.zh.md) | 书面 |
| <a id="n201"></a>N201 | [圈底图上周期为八的有限部件模板](notes/eg64-period-eight-single-cycle-templates.zh.md) | 书面 |
| <a id="n204"></a>N204 | [有限部件图在连通覆盖中的非回退周期](notes/eg64-periods-in-covers-of-finite-pieces.zh.md) | 书面 |
| <a id="n205"></a>N205 | [从二次幂圈反例提取同时固定和移动许多点的短置换字](notes/eg64-permutation-fixed-points.zh.md) | 书面 |
| <a id="n216"></a>N216 | [二次幂张覆盖中的幂圈提升](notes/eg64-power-of-two-sheet-covers.zh.md) | 书面 |
| <a id="n222"></a>N222 | [固定底图的正规覆盖：反例的循环子群与有限份模板](notes/eg64-regular-cover-templates.zh.md) | 书面 |
| <a id="n250"></a>N250 | [可解单值群的奇素数张覆盖中的幂圈](notes/eg64-solvable-prime-sheet-covers.zh.md) | 书面与计算 |
| <a id="n264"></a>N264 | [三对顺次相接的双边在简单阿贝尔覆盖中迫出短幂圈](notes/eg64-three-double-edges.zh.md) | 书面 |
| <a id="n280"></a>N280 | [任意双圈匹配的后继置换必须共同固定许多坐标](notes/eg64-two-cycle-common-fixed-points.zh.md) | 书面 |
| <a id="n323"></a>N323 | [奇阶三阶幂零群的三标签 Haar 图必有十六环或三十二环](notes/haar-class-three.zh.md) | 书面与计算 |
| <a id="n324"></a>N324 | [奇数阶三标签 Haar 图中的十六环](notes/haar-commuting-conjugate.zh.md) | 书面 |
| <a id="n343"></a>N343 | [三正则反例的二阶自同构](notes/involutions.zh.md) | 书面 |
| <a id="n356"></a>N356 | [有限亚阿贝尔群的三标签 Haar 图](notes/metabelian-haar.zh.md) | 书面与计算 |
| <a id="n357"></a>N357 | [奇数阶亚阿贝尔群的单匹配双轨道图](notes/metabelian-split.zh.md) | 书面与计算 |
| <a id="n358"></a>N358 | [亚阿贝尔群顶点传递的图有不超过 32 的二次幂环](notes/metabelian-transitive.zh.md) | 书面与计算 |
| <a id="n367"></a>N367 | [导群幂零的传递群与二次幂环](notes/nilpotent-by-abelian-transitive.zh.md) | 书面与计算 |
| <a id="n368"></a>N368 | [有限幂零群上的三正则 Haar 图](notes/nilpotent-haar.zh.md) | 书面与计算 |
| <a id="n370"></a>N370 | [正规素数幂群的轨道与二次幂环](notes/normal-p-group-orbits.zh.md) | 书面 |
| <a id="n376"></a>N376 | [奇素数幂群的双轨道单匹配图](notes/one-matching-p-groups.zh.md) | 书面与计算 |
| <a id="n389"></a>N389 | [大围长底图上的方向选择](notes/orientations.zh.md) | 书面 |

[返回主题](#topics)

<a id="topic-l"></a>

## 直径、距离层与等深树

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n019"></a>N019 | [等深树叶上的环与二次幂环长](notes/cycles.zh.md) | 书面与计算 |
| <a id="n024"></a>N024 | [小直径图中的二次幂长环](notes/diameter-cycles.zh.md) | 书面与计算 |
| <a id="n060"></a>N060 | [三次二部区段中双轨总路长的变化](notes/eg64-cubic-two-rail-length-changes.zh.md) | 书面 |
| <a id="n061"></a>N061 | [三次二部区段最短双轨之外的多圈分量](notes/eg64-cubic-two-rails-pseudoforest.zh.md) | 书面 |
| <a id="n076"></a>N076 | [直径三的图删去任意指定边后仍有四圈或八圈](notes/eg64-dec10-compact-shore.zh.md) | 书面与计算 |
| <a id="n083"></a>N083 | [直径四的两端图与指定删边](notes/eg64-dec10-native-shore-d4.zh.md) | 书面与计算 |
| <a id="n087"></a>N087 | [补一条边后半径至多二的两端网络](notes/eg64-dec10-radius2-shortcut.zh.md) | 书面与计算 |
| <a id="n106"></a>N106 | [两棵深二树的叶子由任意二因子连接](notes/eg64-dec10-two-trees-leaf-cycles.zh.md) | 书面与计算 |
| <a id="n232"></a>N232 | [最短奇圈的两层邻域](notes/eg64-second-neighborhood-of-a-shortest-odd-cycle.zh.md) | 书面 |
| <a id="n321"></a>N321 | [无四环的最小度三图含至少九个顶点的简单环](notes/foundry-circumference.zh.md) | 书面与计算 |

[返回主题](#topics)

<a id="topic-x"></a>

## 构造、证书与外部结果对照

| 编号 | 专题 | 证明状态 |
| --- | --- | --- |
| <a id="n014"></a>N014 | [任意底图上的七点与十五点部件替换](notes/constructions.zh.md) | 部分 Lean [22](fidelity.zh.md#f22) [24](fidelity.zh.md#f24) |
| <a id="n016"></a>N016 | [两个公开项目对 Erdős 第 64 题提供了什么](notes/cover-certificates-and-switches.zh.md) | 外部对照 |
| <a id="n305"></a>N305 | [8,862 点的有限避环证书](notes/f6-splice.zh.md) | 部分 Lean [20](fidelity.zh.md#f20) [23](fidelity.zh.md#f23) |
| <a id="n380"></a>N380 | [每个偶数阶 $n\ge46$ 都有仅含 16 这一种二次幂环长的连通三正则图](notes/only16.zh.md) | 书面与计算 |
| <a id="n455"></a>N455 | [370 在固定 Tutte–Coxeter 底图上的最优性](notes/tutte-optimum.zh.md) | 书面与计算 |

[返回主题](#topics)
