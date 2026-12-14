# Gaps at the ends of the path spectrum of a critical two-terminal network

[中文原文](eg64-fringes-of-a-critical-two-terminal-network.zh.md) · [Catalogue](../library.en.md#n142) · [Lean scope](../lean.en.md)

> Conditional result, necessary condition or limitation. No complete Lean proof is claimed.

Take an actual power-cycle-free two-terminal network whose terminals have degree at least two and internal vertices degree at least three. Let $D$ consist of all simple terminal path lengths plus one, with extremes $w,2w$. Assume the gcd of the differences is one. For [small critical networks](eg64-spqr-series-order.zh.md), both parities and a difference of one or two already guarantee this. Let

$$
 S_+=\langle D-w\rangle,\qquad S_-=\langle 2w-D\rangle ,
$$

be additive semigroups of nonnegative integers containing zero. Write $R_w$ for the set of recurring residues of sufficiently large powers of two modulo $w$, computed by repeated doubling. We give an explicit criterion allowing variable joints, complementing the [automaton test for arbitrary multiplicities](mixed-two-poles.zh.md).

**Criterion.** Join $r\ge3$ copies of the network in a ring, adding an edge or identifying the terminals at each joint. Infinitely many values of $r$ admit power-cycle-free graphs if and only if there are integers $x,y$ satisfying

$$
 x\notin S_+,\qquad y\notin S_-,\qquad 2x+y\ge0,
 \qquad -(x+y)\bmod w\in R_w .
$$

Negative integers are automatically outside the corresponding semigroup. For the construction take any sufficiently large $P=2^j\equiv-(x+y)\pmod w$ and set $r=(P+x+y)/w$. Identify terminals at $h=2x+y$ joints and add edges elsewhere. Cycles traversing the copies have length set $rD-h$, with extremes $L=P-x,U=2P+y$. For large $P$ the only powers that could lie in this interval are $P,2P$. The required differences from the corresponding extremes are exactly $x,y$, both unavailable. The individual copies also avoid power cycles. The resulting finite simple graph has minimum degree at least three and is therefore a counterexample under the stated hypotheses.

Conversely, by the [fringe formula for fixed sumsets](two-poles.zh.md), there is an integer $c>0$ depending only on $D$ such that $[rw+c,2rw-c]\subset rD$ for all sufficiently large $r$, and each fixed nonnegative distance from an extreme is eventually attainable exactly when it belongs to the corresponding semigroup. A successful ring cannot have $h\ge3c$, since then the right endpoint of $[rw-h+c,2rw-h-c]$ is at least twice its left endpoint. Take an infinite subsequence with fixed $h$ and let $P$ be the largest power strictly below $rw-h+c$. We must have $2P>2rw-h-c$, or $2P$ would lie in the covered interval. Thus $P-(rw-h)$ is bounded. Pass to a further subsequence with this difference fixed at $x$ and put $y=2rw-h-2P$. Both are fixed, $2x+y=h$ and $P+x+y=rw$. Both powers avoid the actual cycle lengths, giving the required gaps.

**Consequences of a gap at just one end.** Let $e$ be the least positive representative of $R_w$, using $1,\ldots,w$, and let $d$ be the least positive representative of $-R_w$. If the ring construction fails to give an infinite family, then

$$
 [\min(e,d+1),\infty)\cap\mathbb Z\subseteq S_+,
 \qquad [d+1,\infty)\cap\mathbb Z\subseteq S_- .
$$

For the first inclusion, given a lower gap $x\ge e$ take $y=-e-x$, so $2x+y=x-e\ge0$. For $x\ge d+1$ one can instead take $y=d-x<0$. For the second inclusion, $p=2^i d$ always represents a residue in $-R_w$. Given an upper gap $p<y\le2p$, take $x=p-y<0$, so $2x+y=2p-y\ge0$. These intervals abut and cover all integers above $d$. If $0\in R_w$, any positive lower gap also permits $y=-x$, so $S_+$ contains all nonnegative integers in the absence of such a family.

For instance if $w$ is odd then $e=1$, so a missing length one step above the shortest terminal path suffices to construct counterexamples. The two semigroup bounds concern reroutings in multiple copies. One network need not realize every difference in its semigroup. To apply the construction to a minimum counterexample of given order, one must separately verify that the constructed graph is smaller.
