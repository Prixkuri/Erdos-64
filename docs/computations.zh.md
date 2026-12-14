# 计算复核与有限证书

[English](computations.en.md) · [分节目录](index.zh.md) · [资料目录](library.zh.md) · [Lean 范围](lean.zh.md) · [程序与数据](../computations)

归档分开列出明确的图数据、有限分类核查和搜索程序。下列 85 条命令均用公开版文件重放过，只覆盖选列项目。核验通过的实例给出上界，完整闭合的搜索可排除其声明范围内的情形，超时无法排除任何剩余情况。结论若适用于任意阶图，有限分类为何足够还要看对应的数学推导。

## 重放选定的计算

从仓库根目录开始，确保命令行可调用 Python 3 和 Node.js。此次重放采用 Python 3.13.5 和 Node.js 24.18.0。这十组命令不需要第三方 Python 模块或 JavaScript 包。请保留 Python 断言。[入口程序](../computations/replay.py)按自身所在目录读取输入，顺序执行各个程序，遇到非零退出码即停止。可以单独选一组缩短核验时间。

~~~sh
python -B computations/replay.py --list
python -B computations/replay.py constructions
python -B computations/replay.py all
~~~

| 组别 | 命令数 | 复核内容及范围 |
| --- | ---: | --- |
| `blocks` | 11 | 五圈回返、三角形分支的 50 个部分图、11,040 个混合粘合配置、六圈小片的 $1,26,12,0$ 个状态，297 个小 theta 链粘合，以及[五端口核](notes/eg64-five-port-good-transitions.zh.md)的有根、无根检验。[短圈](chapters/short-cycles.zh.md) · [小 theta 因子](chapters/factors.zh.md) |
| `constructions` | 6 | 下述三张明确给出的图以及另一底图的模二障碍。[构造上界](chapters/constructions.zh.md) |
| `covers` | 2 | 分别检查 18 份阿贝尔证书和 6 份幂零覆盖的 theta 文件。这些是覆盖论证所用的特定输入。[覆盖与单值群](chapters/symmetry.zh.md) |
| `monodromy` | 6 | 二步商的两种核验在 3,817 个子群上分类一致。三步情形的互异标签分支先从 31,127 个格中筛出 178 个，再处理全部 6,165 个标记共轭类。重复标签另行检查。阿贝尔证书见 `covers` 组。[定理与降阶](notes/eg64-class-three-matching-monodromy.zh.md) |
| `planar` | 5 | 带权平面图、六度点处的三角形配置、直径四**含三角形分支**的证书。后者有 20,932 个状态和 21,781 次存活子状态检查。[平面图](notes/eg64-six-hub-theorem.zh.md) · [直径](notes/diameter-cycles.zh.md) |
| `cactus` | 10 | 两类标记、仙人掌递归谱、末端圈和 theta 核的有限限制。主检查得到七种圈根记录、十种桥根记录和十四种例外位置记录。三臂在分支点的深度奇偶检查得到 2,268、1,162、0 个无序三元组。[仙人掌论证](notes/eg64-dec10-two-mark-all-cacti.zh.md) · [独立复核](notes/eg64-dec10-recursive-cactus-audit.zh.md) |
| `chords` | 19 | 弦跨度密度与取等、十二叶测试、投影和局部四圈。跨度计算有 80 种情形、9,276 个转移。另有[两个尖锐窗口](notes/eg64-hamiltonian-chord-spans.zh.md)和[至多 26 点的 568 种距离分层](notes/eg64-hamiltonian-short-chord-density.zh.md)。[四组投影约束](notes/eg64-dec10-projection.zh.md)逐行用 Python 与 Node.js 独立核对。[后续结果](chapters/latest.zh.md) |
| `shores` | 6 | 短两端岸、半径二捷径与叶子因子的独立检查。不限度数的直径四 C 搜索另列于下。[两端岸](notes/eg64-dec10-compact-shore.zh.md) |
| `local` | 3 | [叶块端路谱](notes/eg64-cut-vertex-leaf-spectra.zh.md)的 263 个可达状态、[两条开路径](notes/eg64-cycle-permutation-rung-obstruction.zh.md)各至 20 点的匹配、[三叶星](notes/eg64-cycle-tripod-shapes.zh.md)的三个最小窗口与三个临界实例。 |
| `further` | 17 | 至 12 点的标记图检查、长度参数至 11 的短端耳、451 状态的路径宽递推、最后窗口为 28 的双跨度检查及其他局部分类。[路径展开](notes/eg64-cubic-path-expansions.zh.md)对三张图的所有圈长逐项比较两种精确算法。[匹配结果](chapters/matchings.zh.md) |

[五圈簇核验](../computations/verify_pentagon_clusters.py)中，单回返只在长度 2 至 6 可能失败。对两个出口构成的三个圈，三者全部失败的配置数为零。这里采用 [N393](notes/pentagon-cluster-reset.zh.md) 和 [Lean 第 04 项](fidelity.zh.md#f04) 的转弯规则。普通五圈 $P$ 只在相位 2 用 B，经过 $T$ 或 $K$ 后相位重置为 0。另一次[独立的 AAAB 检查](../computations/verify_pentagon_cluster_returns.py)按位置连续推进相位，$P$ 在相位 3 用 B。它留下两个互为反射的有标号例外，合为一种末段，还须用程序开头的最长路改道论证。两次枚举的转弯规则和输出要分别读取。

[奇臂 theta 压缩检查](../computations/verify_dec10_short_theta_compressed.py)的 156 个许可长度类中，52 个类含幂圈，另 104 个类在所检查的深度赋值下有冲突。计数仅针对编码条件。把该压缩用于一般圈秩二核心的任意附树还需要独立论证。[短 theta 的论证范围](notes/eg64-dec10-short-theta.zh.md)

另一项[挂树高度检查](notes/eg64-dec10-odd-theta-branches.zh.md)采用长臂归约的假设。挂树高度至多 30 时，14,119 个候选臂词中有 6,001 个相容无序对，没有两两相容的三臂组。这项检查给出必要的高度与阶数下界，未排除任意高度。

## 三张三正则图

记 $f(k)$ 为避开 $4,8,\ldots,2^k$ 的三正则图的最小阶数。现有数据给出 **$f(5)\le370$ 和 $f(6)\le8862$**。370 点构造的最优性限定在特定底图和特定部件库内。[固定底图的证明](notes/tutte-optimum.zh.md)

| 点数 | 边数 | 已排除的幂长 | 首个幂长 | 主要输入 |
| ---: | ---: | --- | ---: | --- |
| 370 | 555 | 4、8、16、32 | 64 | [边表](../computations/erdos64_370_edges.txt) · [Lean 见证](../lean/Erdos64/Witness370.lean) |
| 9,076 | 13,614 | 4、8、16、32、64 | 128 | [620 点底图](../computations/k3_g15_n620.g6) · [部件选择](../computations/k3_g15_n620.choices) |
| 8,862 | 13,293 | 4、8、16、32、64 | 128 | [610 点底图](../computations/splice-f6-ranked.g6) · [部件选择](../computations/splice-f6-ranked.choices) |

[370 点检查器](../computations/verify_erdos64_370.py)重建全图、与所附边表比较并核查禁长。明确给出的 64 圈本身只证明该长度存在。对另两张图，[直接检查器](../computations/verify_f6.py)在展开图上检查部件和外边的短替代路。另有独立程序枚举底圈与可达长度。每份部件仅有三条外边，跨部件简单圈在每个所经部件必须使用两条，故投影为简单底圈。每步至少贡献三，排除到 64 只需查至 21 步底圈。[9,076 点](../computations/crosscheck_9076.py)查了 100,037 个底圈，[8,862 点](../computations/crosscheck_splice_f6.py)查了 101,634 个。两者均得到最短跨部件圈长 65，并找到了可展开至 128 的底圈。

620 点底图来自 [House of Graphs](https://houseofgraphs.org/data/cages/k3_g15_n620.g6)，SHA-256 为 `717228022c6efc0eb8a332e2ead749c7e2cc97ba56bcd9d4b02239d914b7540f`。9,076 点图用了 592 份十五点部件和 28 份七点部件。由[方向数据](../computations/k3_g15_n620.orientation)执行[贪心缩减](../computations/shrink_f6.py)可复现全部 620 个部件选择。[拼接构造](notes/f6-splice.zh.md)再删去五对相邻底点，替换另外八个部件，最终使用 574 份十五点件和 36 份七点件。搜索和重新生成程序可能覆盖同名输出文件，宜在输入副本上运行。以上重放命令只核查现有数据。

## 两项单独运行的原生程序

[直径四两端图的证明](notes/eg64-dec10-native-shore-d4.zh.md)在**实边图** $H$ 上检查圈，在 $H+st$ 中测量距离。补边不能用于证明 $H$ 内存在圈。以下在计算目录中用 GCC 和标准开发头文件编译 [C 程序](../computations/verify_dec10_d4.c)。程序第二个参数为单次时限秒数。

~~~sh
cd computations
gcc -O3 -std=c11 verify_dec10_d4.c -o shore4
for k in 1 2 3 4 5 6 7 8; do ./shore4 "$k" 3600 4 || break; done
~~~

八个完整根搜索都未加实度上限，均返回 `CLOSED`。按端距从小到大，节点数依次为 2,130,915、2,635,229、4,656,475、11,642,952、2,218,417、752,508、48,940、1,016，共 **24,086,452 个搜索节点**。搜索中实际出现的最大状态有 35 点，定理本身不限制宿主阶数。达到容量上限、超时或找到完成候选都会返回 `UNDECIDED`。

[独立 JavaScript 程序](../computations/crosscheck_dec10_compact_shore_d4.mjs)在实度至多三和不限制实度两种条件下均闭合了全部八种端距。不设上界时，按端距递增的状态数为 1,549,214、2,024,979、3,712,286、9,319,555、1,845,278、609,469、44,118、981，合计 **19,105,880 个状态**。该实现会跳过部分已闭合的重复状态。以下为从 `computations` 目录运行的 PowerShell 命令，不计入常规重放。程序的单次状态数上限默认为 4,000,000。遇到任何上限均不能据此判定闭合。

~~~powershell
$env:EG64_REAL_MAX_DEGREE=3
node crosscheck_dec10_compact_shore_d4.mjs 240 1 2 3 4 5 6 7 8
$env:EG64_REAL_MAX_DEGREE=0
$env:EG64_MAX_STATES=24000000
node crosscheck_dec10_compact_shore_d4.mjs 12600 1 2 3 4 5 6 7 8
~~~

另有一份 [nauty 独立检查器](../computations/crosscheck_dec10_max_orbits_nauty.c)，采用 [nauty 2.9.3](https://users.cecs.anu.edu.au/~bdm/nauty/)。把 C 文件复制到完成配置的 nauty 源码目录，按文件开头的命令编译，对 2 至 15 的各个阶数运行 `./gengfd -cf N`，不要加 `-u`。13、14、15 点的无四圈、八圈连通图分别有 179,430、797,282、3,636,897 个同构类，各阶均无可行标记。[标记规则和推论](notes/eg64-dec10-largest-orbits.zh.md)

## 另行运行的 27 项检查

以下程序已逐个运行，全部正常退出。它们不在上面的 85 条命令中。进入 `computations` 后，运行 `python -B -E -X utf8 verify_abelian_rectangles.py`，再按表替换文件名即可。程序均不带位置参数。比如第一项核对了 $K_6$ 中 12,600 对相交圈，双跨度程序 `verify_two_span_cycle_matching.py` 检查了 400 个模板。各自的模型和结论范围仍按对应专题理解。

<details><summary>按问题查看这 27 个程序</summary>

| 主题 | 文件名 |
| --- | --- |
| 覆盖与群 | [`verify_abelian_rectangles.py`](../computations/verify_abelian_rectangles.py) · [`verify_cap_lifts.py`](../computations/verify_cap_lifts.py) · [`check_split_27.py`](../computations/check_split_27.py) · [`verify_prime_affine_covers.py`](../computations/verify_prime_affine_covers.py) |
| 五圈与多边形因子 | [`verify_pentagon_cluster_turns.py`](../computations/verify_pentagon_cluster_turns.py) · [`verify_pentagon_cluster_returns.py`](../computations/verify_pentagon_cluster_returns.py) · [`verify_pentagon_cluster_singleton.py`](../computations/verify_pentagon_cluster_singleton.py) · [`heptagon_factor_turns.py`](../computations/heptagon_factor_turns.py) · [`polygon_factor_returns.py`](../computations/polygon_factor_returns.py) |
| 端口与小割 | [`verify_defect_thirteen_boundary.py`](../computations/verify_defect_thirteen_boundary.py) · [`verify_defect_thirteen_ports.py`](../computations/verify_defect_thirteen_ports.py) · [`eg64_three_cut_odd_core_verify.py`](../computations/eg64_three_cut_odd_core_verify.py) · [`eg64_six_port_crosscheck.py`](../computations/eg64_six_port_crosscheck.py) |
| 面、六圈与加权图 | [`eg64_288_verify.py`](../computations/eg64_288_verify.py) · [`facial_patch.py`](../computations/facial_patch.py) · [`verify_hex_patch.py`](../computations/verify_hex_patch.py) · [`verify_hex_patch_odd_pair.py`](../computations/verify_hex_patch_odd_pair.py) · [`verify_hexagon_edge_defects.py`](../computations/verify_hexagon_edge_defects.py) |
| 匹配与弦跨度 | [`verify-two-spans.py`](../computations/verify-two-spans.py) · [`verify_low_multiplicity_chords.py`](../computations/verify_low_multiplicity_chords.py) · [`verify_matching_period_width.py`](../computations/verify_matching_period_width.py) · [`verify_two_span_cycle_matching.py`](../computations/verify_two_span_cycle_matching.py) |
| 最长圈、打包与谱界 | [`foundry-circumference.py`](../computations/foundry-circumference.py) · [`verify_feedback_six.py`](../computations/verify_feedback_six.py) · [`verify_local_walk_obstruction.py`](../computations/verify_local_walk_obstruction.py) · [`verify_short_rank_four.py`](../computations/verify_short_rank_four.py) · [`verify_spectral_deletion.py`](../computations/verify_spectral_deletion.py) |

</details>

## 端路长度的两种独立检查

设有限简单图 $H$ 的两个不同端点 $s,t$ 各至少二度，其余点至少三度，$H+st$ 二点连通，且 $H$ 不含四、八、十六圈。[加耳归约](notes/eg64-long-terminal-paths-in-two-ended-networks.zh.md)与[后续检查](notes/eg64-dec10-external.zh.md)给出一条至少十六步的简单 $s,t$ 路，不设直径上限。以下两次运行从 `computations` 目录执行，不计入上表的 85 条命令。第一份[检查器](../computations/verify_dec10_terminal_ears.mjs)枚举不交接路，第二份[检查器](../computations/crosscheck_short_terminal_ears.mjs)直接在加耳后的图上检查端路。

~~~sh
node verify_dec10_terminal_ears.mjs 12 13 14 15
node crosscheck_short_terminal_ears.mjs 15
~~~

直接法一旦在新图中得到过长端路，就跳过同一对端点间更长的耳。旧图没有过长端路，故该路必经过整条新耳，换成长耳后仍然过长。两种方法在 12 至 15 档的状态数与叶数全部相同。直接法可能耗时数小时，可分段运行。最后一档用 `node crosscheck_short_terminal_ears.mjs 15 15` 单独重放，共访问 284,444 个状态、155,305 个叶子。不能据此排除最长端路为 16 的情形。

## 其他程序

[计算目录](../computations)还保留未列入上述各组的搜索和核验程序。论证和参数范围按各专题说明读取。部分单独程序会写出数据，或者需要 `z3-solver`、C++、C#、[plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) 等其他软件和外部目录数据。专题中的命令除另有说明外均从 `computations` 目录执行。未收录枚举日志、可执行文件或外部论文原件。[Lean 依赖独立核验](declarations.zh.md)
