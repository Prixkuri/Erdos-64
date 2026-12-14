# Two equal cycles joined by an arbitrary perfect matching

[中文原文](cycle-permutation.zh.md) · [Catalogue](../library.en.md#n018) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let both base cycles have length $n\ge3$, indexed modulo $n$. Match outer vertex $i$ to inner vertex $\pi(i)$, with $\pi$ an arbitrary permutation. This cubic graph is called a cycle permutation graph. See [Goedgebeur, Renders and Van Overberghe](https://arxiv.org/abs/2411.12606).

## Two edge spans

**Proposition.** Project the outer edges to the cyclic order of the inner cycle, regarding $i(i+1)$ as a chord $\{\pi(i),\pi(i+1)\}$. If there are at most two circular distances among these chords, the graph has a simple cycle of length 4, 8 or 16.

Call the inner cycle blue and the projected outer cycle red. In the actual graph, vertices with the same label in different colors are joined by a matching edge. Each change of color uses one such edge. A common edge of the two colors immediately gives a 4-cycle. Two disjoint red chords $\{x,x+d\},\{x+1,x+d+1\}$ give an 8-cycle using these two red edges, two blue edges and four matching edges.

Thus in the absence of a 4- or 8-cycle, for each nondiametral span $1<d<n/2$ orient every red chord from its unique start $x$ to $x+d$. These starts are pairwise nonadjacent on the blue cycle, at most $\lfloor n/2\rfloor$ in number. For diameters $d=m$ when $n=2m$, count starts modulo $m$, once per diameter. Again consecutive starts are impossible, giving at most $\lfloor m/2\rfloor$ diameters.

To supply exactly $n$ red edges with at most two spans, we must have $n=2m$ with two nondiametral spans occurring $m$ times each. An independent set of $m$ blue vertices is the whole even or odd class. Both spans must be odd. Otherwise all chords of an even span would form a 2-regular graph on one parity class and saturate its red degrees, contradicting connectivity of the red cycle. Each type therefore forms a perfect matching, joining every blue even point $2i$ to $2i+D$ or $2i+E$ for fixed odd $D,E$. Starting at an even point and taking first one and then the other red type leads after two edges to $2(i+t)$ with $t=(D-E)/2\bmod m$. Connectivity gives $\gcd(t,m)=1$. Two blue steps lead from $2i$ to $2(i+1)$.

First assume $m\ge7$. Put $\|x\|_m=\min(x\bmod m,(-x)\bmod m)$. In even-point coordinates consider $0,at,at+b,b$. Use two red arcs of length $2a$ from $0$ to $at$ and $b$ to $at+b$, and two blue arcs of length $2b$ from $0$ to $b$ and $at$ to $at+b$. If

$$\|bt^{-1}\|_m>a,\qquad \|at\|_m>b,$$

the two arcs of each color are vertex-disjoint. Adding four matching edges gives a simple cycle of length $4a+4b+4$.

* If $t\not\equiv\pm1,\pm2$, take $(a,b)=(1,2)$. Then $\|t\|_m>2$ and $2t^{-1}$ is distinct from $0,\pm1$, giving a 16-cycle.
* If $t\equiv\pm2$, invertibility makes $m$ odd. Take $(a,b)=(2,1)$. Then $\|2t\|_m=\|4\|_m>1$ and $\|t^{-1}\|_m=(m-1)/2>2$, again giving a 16-cycle.
* If $t\equiv\pm1$, choosing the orientation and origin of the red cycle puts the matching in the form $\pi(2i)=2i,\ \pi(2i+1)=2(i+h)+1$ for fixed $h$. If $\|h\|_m\le1$, a common edge gives a 4-cycle. If $h=\pm2$ modulo $m$, a red edge has images five steps apart on the blue cycle and gives a cycle of length $1+5+2=8$. If $\|h\|_m\ge3$, take red arcs $[0,6]$ and $[1-2h,5-2h]$. They are vertex-disjoint modulo $2m$, since an intersection would make $2h$ congruent to an even integer between $-5$ and $5$. Their four endpoint images on the blue cycle are $0,6,1,5$. Take the two blue edges from $0$ to $1$ and $5$ to $6$ to obtain length $6+4+1+1+4=16$.

For $3\le n\le12$ enumerate the two odd spans and start parities, at most four parameters. The program `verify-two-spans.py` directly finds a 4-, 8- or 16-cycle in every remaining connected case. The proposition includes every affine permutation $\pi(i)=ai+b$. The affine case already gives a 4- or 8-cycle because all projected red edges are translates of a single step.

## Infinitely many orders for arbitrary matchings

Every even $n$ forces a simple cycle of length $n+2$. Consider $i+\pi(i)$ modulo $n$. If all are distinct, their sum is congruent to $\sum_i i$, yet it also equals $2\sum_i i$ modulo $n$. For even $n$, $\sum_i i\equiv n/2\ne0$, a contradiction. Thus distinct labels $i,j$ have the same sum. The corresponding forward arc lengths in the two cycles are positive integers adding to $n$. These arcs and the two matching edges give the required cycle. This reaches a power of two for $n=2^k-2$. For $n=2^k$ the base cycle itself suffices.

## An explicit bound for random matchings

For uniform random $\pi$ fix an integer $4\le q\le n/2$. For each unordered pair of outer vertices at circular distance $d\in\{1,\ldots,q-3\}$ let its event be that the corresponding blue vertices have distance exactly $q-2-d$. Each hit gives a $q$-cycle using exactly two matching edges. There are $n(q-3)$ events of probability $p=2/(n-1)$ each. The number $X$ of hits has mean $\mu=2n(q-3)/(n-1)$.

Given the two images for another distinct event, the conditional probability is at most $2/(n-2)$ if the outer pairs share a point. If disjoint, after choosing the first image there are at most two choices for the second, giving at most $2/(n-3)$. Thus $\operatorname{Var}(X)\le\mu+2\mu^2/(n-3)$. Chebyshev's inequality gives

$$\Pr[X=0]\le \frac{n-1}{2n(q-3)}+\frac{2}{n-3}.$$

Taking $q$ to be the largest power of two at most $n/2$ makes this $O(1/n)$. This covers almost all matchings and gives no deterministic guarantee for an individual permutation.

## An obstruction to using just two matching edges

For outer vertices $i,j$ with forward arc length $d$ and corresponding inner forward arc length $e$, the four cycle lengths using their two matching edges are $2+a+b$, where $a\in\{d,n-d\}$ and $b\in\{e,n-e\}$. The program `cycle-permutation.py` enumerates these lengths. For instance the permutation at $n=18$

$$ (0,2,9,1,11,3,13,5,15,7,17,10,12,8,14,6,16,4) $$

has no power cycle using only two matching edges. Run `python cycle-permutation.py 18` to reproduce this. Cycles using more matching edges require a separate check. This permutation does not disprove the conjecture. The full case of arbitrary matchings of two cycles remains unresolved here.

**Programs and inputs**
[`cycle-permutation.py`](../../computations/cycle-permutation.py) · [`verify-two-spans.py`](../../computations/verify-two-spans.py)
