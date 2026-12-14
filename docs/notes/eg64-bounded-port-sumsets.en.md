# Sumsets of bounded port-to-port length spectra

[中文原文](eg64-bounded-port-sumsets.zh.md) · [Catalogue](../library.en.md#n042) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Along a simple base cycle suppose each piece is visited once and the simple path between its entry and exit ports can be chosen independently. The set of expanded cycle lengths is the sum of these sets of path lengths translated by the fixed number of joining edges. We give a congruence criterion for gaps in the middle of this sumset.

**Lemma.** Let $A_1,\ldots,A_r$ be nonempty finite sets of integers of diameter at most a positive integer $M$. Write
$$
A=A_1+\cdots+A_r,\qquad L=\sum_i\min A_i,\qquad U=\sum_i\max A_i.
$$

Suppose at least $M+d-1$ different indices have a pair of elements differing by $d$ in their sets, where $1\le d\le M$. Put $C=(M+3d-3)M$. For each integer $L+C\le t\le U-C$ we have
$$
t\in A\quad\Longleftrightarrow\quad t\bmod d\in A\bmod d.
$$

In particular, trimming $4M^2$ from either end leaves gaps determined entirely by the attainable residues modulo $d$.

**Proof.** Choose $M+d-1$ indices supplying difference $d$ and call their set $I$. For each $i\in I$ take a pair $p_i,p_i+d$ and start at $p_i$. Start all other sets at their minima.

Suppose $t\bmod d$ is attainable. Take a choice giving that residue and record the changes from the initial values. Among any $d$ changes in any order, two of the $d+1$ prefix sums including the empty prefix agree modulo $d$. Thus a nonempty group of changes summing to zero modulo $d$ can be dropped. Repeat until at most $d-1$ changes remain. Fix the corresponding choices from the residue witness, writing $F$ for their index set. All other positions keep their initial values, giving total $B\equiv t\pmod d$.

At least $M$ positions remain in $I\setminus F$. Independent additions of $0$ or $d$ there give a full progression from $B$ of step $d$ and span at least $Md$. For each index outside $I\cup F$ let $h_i$ be the difference between maximum and minimum. The same prefix-sum argument groups these indices into sets of at most $d$ with sums of $h_i$ divisible by $d$, leaving at most $d-1$ indices ungrouped. Leave the ungrouped positions at their minima and switch each group in turn to its maxima. Each step adds a nonnegative multiple of $d$ at most $Md$, so the translates of the progression meet or overlap in the same residue class.

The resulting progression has no gaps in its class. Its first term $B$ is at distance at most $(|I|+|F|)M$ from $L$. At the last step's highest value only $I\cup F$ and the ungrouped positions can still fall short of their maxima. The last term therefore lies within $(|I|+|F|+d-1)M\le C$ of $U$. The progression contains every integer in the indicated interval congruent to $t$. The reverse implication follows by reduction modulo $d$. ∎

**When there are no gaps.** If at least $d-1$ indices $i$ each have the property that the gcd of $d$ and all differences in $A_i$ is one, then $A\bmod d$ contains every residue. Indeed translate each set to contain zero. Adding any of these sets to a nonempty proper subset modulo $d$ strictly increases its size. Otherwise the subset would be invariant under translation by every difference of the summand, and these differences generate the full cyclic group. At most $d-1$ additions suffice. For $d=1$ the conclusion is automatic.

Thus if at least $M(2M-2)+1$ pieces each have two distinct options, classify them by one positive difference per piece. Some $d$ occurs in at least $2M-1\ge M+d-1$ pieces. If each nonsingleton set has differences of gcd one, every integer in the middle is attained. For even targets only, when $d=2$ it suffices that one even total be attainable.

**Application to simple cycles.** The joining-edge count can be absorbed into a translation of any $A_i$. Fix a base cycle as in the opening paragraph. Suppose its extreme expanded lengths are $L,U$, all residues are attainable in the middle and $L+C\ge4$. Then $U-2L\ge3C$ ensures a simple power-of-two cycle after expansion. The least power of two at least $L+C$ is at most $2(L+C)\le U-C$. If only some residues are attainable one must also check the residue of this power.

**Three-port pieces in a minimum counterexample.** In a general counterexample of minimum order suppose each piece used is a singleton or a 2-connected subcubic piece with exactly three degree-two ports and all other vertices cubic. A piece of the latter kind contains a cycle and has only three vertices of degree below three inside it. By Theorem 6.8 it contains an odd cycle. Two vertex-disjoint paths from the chosen ports to that cycle and the two choices of arc on it give terminal paths of both parities. Theorem 4.3 of Lyngsie–Merker also gives paths between each chosen pair of ports differing in length by one or two. See [bipartite reduction, Theorem 6.8](../chapters/reductions.en.md#sec-6-8) and [Lyngsie–Merker, Theorem 4.3](https://arxiv.org/pdf/1904.05076#page=13).

Write $Z=U-2L$ and again assume a spectrum diameter bound $M$ for each piece. If $Z\ge3M(M+3)$, the base cycle has a power-of-two expansion. Indeed if it visits $q$ nonsingleton pieces then $Mq\ge U-L=Z+L$, giving $q\ge2M$. At least $M$ pieces offer a difference of one or at least $M+1$ offer a difference of two. Use $d=1$ in the first case and $d=2$ with both total parities attainable in the second. In both cases $C\le M(M+3)$, so the preceding argument applies. The same cycle's $Z$ already controls the number of nonsingletons.

Earlier arguments treat parity when each piece offers a difference of one or two, and a case with one fixed repeated spectrum. Here the remaining choices and residues can vary freely as long as one bounded positive difference is repeated sufficiently often. See [parity filling](expander-three-ports.zh.md), [two-port pieces in §6.12](../chapters/separators.en.md#sec-6-12) and [a repeated fixed port spectrum](weighted-theta-splits.zh.md).
