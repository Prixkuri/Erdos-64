# 8,862 点的有限避环证书

[English catalogue](../library.en.md#n305) · [资料目录](../library.zh.md#n305) · [Lean 范围](../lean.zh.md) · [计算目录](../../computations)

> 部分形式化。仅下列对应声明受 Lean 保证。 [610 点底图和 8,862 点计数](../../lean/Erdos64/SpliceCertificate.lean#L142)及[部件检查](../../lean/Erdos64/SpliceCertificate.lean#L207)使用原生计算。把这些输出解释为展开图无所列禁长还需书面投影论证和程序核验。

610 点三正则底图的 574 个顶点使用 $H_{15}$，36 个顶点使用 $H_7$。最终图有 $574\cdot15+36\cdot7=8862$ 个顶点和 13,293 条边，连通且三正则，避开长度为 4、8、16、32、64 的环，因而 $f(6)\le8862$。最短跨部件环长为 65，图中有 128 环。

## 核验

在计算目录中用普通 Python 3 执行下列命令，保留默认断言。

```powershell
python verify_f6.py splice-f6-ranked.g6 splice-f6-ranked.choices
python crosscheck_splice_f6.py splice-f6-ranked.g6 splice-f6-ranked.choices
```

第一项在展开图上检查顶点度数、连通性、部件内的简单环，并依次断开每条外部边，查找其端点之间至多 63 步的替代路。第二项自行枚举各部件端口间的路径长度和底图中的简单环。展开环经过一个部件时使用偶数条外部边，而该部件只有三条外部边，所以每个跨部件简单环投影为一个底图简单环。每步跨部件长度至少为 3，因此只需枚举至多 21 条边的底环。共查 101,634 个，精确的最短跨部件环长为 65。第二项另外打印一个可以展开成 128 环的底环。

| 文件 | SHA-256 |
|---|---|
| `splice-f6-ranked.g6` | `DE5A7196DC9306E865F78261DA13FF80E19F18D977763FB6F42581E7EC697BFE` |
| `splice-f6-ranked.choices` | `C95E45B2DCF0626A57B9E3797F47828542D62C03F26471C10678193A8A0EB433` |

## 搜索经过

起点为已有的 9,076 点证书。删去底图中的两个相邻顶点后，保留四个外邻的端口身份，并按一个配对重新接边。原方向下，第一轮的 2,790 种候选均不能通过 64 步界。允许重新选择保留部件的方向后，对有可能展开到 64 步以内的每个底环计算长度下界，并调整方向以满足这些下界。成功删去了五对 $H_{15}$ 顶点，又将保留的八个 $H_{15}$ 改为 $H_7$，一共少 214 个顶点。每步搜索均有预算；最终证书可直接核验。

从原始数据副本用 Node.js 重新生成 8,986、8,926、8,878、8,862 四个阶段结果，最终的底图与部件选择均逐字节相同。下列四条命令会依次写出阶段证书，最后一条会重写同名最终证书；只核验时执行上面的 Python 命令即可。

```powershell
node splice-f6.mjs k3_g15_n620.g6 k3_g15_n620.choices splice-f6-best 64 8
node splice-f6.mjs splice-f6-best.g6 splice-f6-best.choices splice-f6-round2 113 100
node splice-f6.mjs splice-f6-round2.g6 splice-f6-round2.choices splice-f6-shrunk 553 0 0 45
node splice-f6.mjs splice-f6-shrunk.g6 splice-f6-shrunk.choices splice-f6-ranked 414 0 0 60 --rank
```
