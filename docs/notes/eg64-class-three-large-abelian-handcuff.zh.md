# 三步幂零单值群的大阿贝尔商中至多六十四步的幂圈

[English](eg64-class-three-large-abelian-handcuff.en.md) · [资料目录](../library.zh.md#n046) · [Lean 范围](../lean.zh.md)

> 书面结果，未声明完整 Lean 证明。

**定理。** 设有限连通简单三匹配覆盖的忠实单值群 $P=\langle a,b\rangle$ 幂零类恰为三，左右两侧各以 $H\backslash P$ 编号，匹配标签为 $1,a,b$。记 $A=P/(H[P,P])$。若三个标签在 $A$ 中互异且 $|A|>196$，原图含长 $16$ 或 $64$ 的简单圈。$H$ 不必正规。这是[二步情形手铐构造](eg64-class-two-large-abelian-handcuff.zh.md)的再一次拼接。

以下用 $[x,y]=x^{-1}y^{-1}xy$，记 $c=[a,b]$、$u=[c,a]$、$v=[c,b]$、$Z=\gamma_3(P)=\langle u,v\rangle$。$Z$ 非平凡且居中。$c$ 的共轭类恰为 $cZ$：分别用 $a,b$ 共轭可乘上 $u,v$，两者均居中。忠实性给出 $H\cap Z=1$，故 $H$ 与 $cZ$ 最多交于一个元素。于是对任意 $d\in cZ$ 和均匀随机的 $g\in P$，有

$$\Pr(gdg^{-1}\in H)\le 1/|Z|.$$

同一事件也可用 $d^{-1}$ 表示，因为 $H$ 是子群。

## 记录六十四步中全部可能的重合

将 $0,1,2$ 分别读作标签 $1,a,b$。从左点开始，每个偶数位（从零编号）右乘对应标签，每个奇数位右乘其逆。令 $R_k$ 表示将下列十六位词循环左移 $k$ 位，令 $\operatorname{rev}$ 表示倒序：

$$W=\mathtt{0120121010210201},\qquad Q=R_{10}(W)\,(\mathtt{10})^8\,\operatorname{rev}(R_2(W))\,(\mathtt{01})^8.$$

先在整数阿贝尔格上记录 $Q$ 的前缀点（起点计入，终点不重复计入）。有 $41$ 个不同的带左右侧标记的位置。下节保证在适当重排匹配后，这 $41$ 个位置在 $A$ 中仍各不相同。记 $p_i\in P$ 为 $Q$ 从零到 $i$ 步的乘积。起点取 $Hg$ 时，二前缀同侧且实际重合当且仅当 $g p_i p_j^{-1}g^{-1}\in H$。具有相同整数投影的 $0\le i<j<64$ 共 $23$ 对。下表中各相对词已按“必要时取逆使 $c$ 指数为正”归一化。

| 前缀对 | 相对词，允许取逆 | 对数 |
|---|---|---:|
| $(0,16)$ 及 $(i,80-i)$，$17\le i\le32$ | $u^{\pm2}$ | 17 |
| $(4,14),(5,13),(6,12)$ | $c u^2v^{-1}$ | 3 |
| $(34,44),(35,43),(36,42)$ | $c u^{-11}v^{-1}$ | 3 |

在自由三步幂零群中，$p_{64}=1$，且 $p_{16}=u^{-2}$。若 $u^2\ne1$，上表前十七对因中心自由作用而在所有起点均不重合。其余两种可能的坏事件各占至多 $1/|Z|$ 的起点；此时 $|Z|\ge3$，故可同时避开，$Q$ 闭合成简单 $64$ 圈。若 $u^2=1$，前十六步已闭合。只看 $0\le i<j<16$，表中仅第二种相对词出现。这一个坏事件可避，因为 $|Z|\ge2$，从而得到简单 $16$ 圈。

## 阿贝尔商的阶数门槛

把未重标的两个阿贝尔生成元看作 $\mathbb Z^2$ 的标准基，核为 $K$。对实际的 $41$ 个格点取全部同侧差，忽略整体负号并略去因商标签互异而非零的三个差 $(0,1),(1,0),(1,-1)$，剩下的恰为

$$D=\{(1,1),(14,-1),(14,0)\}\ \cup\ \{(s,t):2\le s\le13,\ t=-1,0,1\}.$$

若原构造发生额外重合，取 $r=(r_1,r_2)\in D\cap K$。令 $h(x)=\det(r,x)$。将 $0,a,b$ 中高度最低的标签作为新原点，最高者减去新原点作为新 $a$，第三者减去新原点作为新 $b$。三者原高度为 $0,-r_2,r_1$，故新 $a,b$ 的高度 $p,q$ 满足 $1\le p\le14$、$0\le q\le p$。每个新危险差 $s a+t b$ 都有 $1\le sp+tq\le14p\le196$。若仍碰撞，$K$ 就含两个行列式非零且绝对值至多 $196$ 的向量，迫使 $|A|\le196$，矛盾。在非交换群中对应的标签改为 $s_i s_o^{-1}$，用右侧坐标重标实现，仍生成同一群 $P$。上述自由三步词恒等式对新两生成元同样成立，新的 $u,v$ 仍生成同一 $Z$。

## 可运行的代数和投影核验

以下只用 Python 标准库。将 $a,b$ 分别代为 $1+X,1+Y$，在非交换整数多项式中舍弃总次数超过三的项。这个计算能分别认出表中的相对词：两个词的阿贝尔投影相同时，其相对词在自由三步幂零群的交换子群内，可以写成 $c^z u^p v^q$。确实，模 $\gamma_3$ 的交换子群由 $c$ 生成，而三重交换子由中央的 $u,v$ 生成。$XY,X^2Y,XY^2$ 三项的系数分别等于 $z,-z-p,q$，可唯一恢复这三个指数。四重交换子的展开从四次项开始，截断对自由三步群的词是良定义的。

```python
from collections import defaultdict
from itertools import combinations, permutations

def product(f, g):
    out = defaultdict(int)
    for s, x in f.items():
        for t, y in g.items():
            if len(s) + len(t) <= 3:
                out[s + t] += x*y
    return {k: v for k, v in out.items() if v}

def inverse(f):
    # (1-N)^{-1} = 1+N+N^2+N^3 to this order.
    neg = {k: -v for k, v in f.items() if k}
    term = {'': 1}
    out = defaultdict(int, term)
    for _ in range(3):
        term = product(term, neg)
        for k, v in term.items():
            out[k] += v
    return {k: v for k, v in out.items() if v}

def exponents(f):
    assert f.get('X', 0) == f.get('Y', 0) == 0
    z = f.get('XY', 0)
    return z, -z - f.get('XXY', 0), f.get('XYY', 0)

W = '0120121010210201'
def rot(k):
    return W[k:] + W[:k]
word = rot(10) + '10'*8 + rot(2)[::-1] + '01'*8
prefix = [{'': 1}]
visits = defaultdict(list)
for i, letter in enumerate(word):
    f = prefix[-1]
    visits[(f.get('X', 0), f.get('Y', 0), i % 2)].append(i)
    letter_poly = [{'': 1}, {'': 1, 'X': 1}, {'': 1, 'Y': 1}][int(letter)]
    prefix.append(product(f, inverse(letter_poly) if i % 2 else letter_poly))
assert len(visits) == 41 and prefix[64] == {'': 1}
assert exponents(prefix[16]) == (0, -2, 0)
collisions = defaultdict(set)
for visits_here in visits.values():
    for i, j in combinations(visits_here, 2):
        exps = exponents(product(prefix[i], inverse(prefix[j])))
        key = max(exps, tuple(-x for x in exps))
        collisions[key].add((i, j))
assert dict(collisions) == {
    (0, 2, 0): {(0, 16)} | {(i, 80-i) for i in range(17, 33)},
    (1, 2, -1): {(4, 14), (5, 13), (6, 12)},
    (1, -11, -1): {(34, 44), (35, 43), (36, 42)},
}
diff = {max((x-a, y-b), (a-x, b-y))
        for (x, y, s), (a, b, t) in combinations(visits, 2) if s == t}
D = {(1, 1), (14, -1), (14, 0)} | {
    (s, t) for s in range(2, 14) for t in (-1, 0, 1)}
assert diff == D | {(0, 1), (1, 0), (1, -1)}
for u0, v0 in D:
    heights = [0, -v0, u0]
    for low, high, middle in permutations(heights):
        if low <= middle <= high and low < high:
            p, q = high-low, middle-low
            values = [s*p + t*q for s, t in D]
            assert min(values) >= 1 and max(values) <= 196
print('41 projected positions, 23 repeated pairs, determinant bound 196')
```
