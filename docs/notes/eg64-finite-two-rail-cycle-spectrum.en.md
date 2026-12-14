# Finite closures of periodic two-rail strips and their power cycles

[中文原文](eg64-finite-two-rail-cycle-spectrum.zh.md) · [Catalogue](../library.en.md#n135) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Take $p$ finite connected simple graphs $H_0,\dots,H_{p-1}$ with two distinct terminals each. Arrange disjoint copies with period $p$, writing $x_i,y_i$ for the terminals of column $i$. Add edges $x_ix_{i+1},y_iy_{i+1}$ between successive columns to form an infinite strip. Let $L_i$ be the set of lengths of all simple terminal paths in that column and $C_i$ its set of internal simple cycle lengths, both extended periodically with period $p$. A power below means a power of two of size at least four.

For a multiple $N\ge3$ of $p$, keep columns $0,\ldots,N-1$ and add the last two rail edges. For $\tau=0$ add $x_{N-1}x_0,y_{N-1}y_0$, and for $\tau=1$ add $x_{N-1}y_0,y_{N-1}x_0$. Call these the parallel and twisted closures respectively. The two edges define the twisted closure directly. No column needs an automorphism interchanging its terminals.

## All cycle lengths in the finite graph

Both closures contain all lengths in each $C_i$ and all numbers of the form

$$
2d+a+b,\qquad 0\le i<N,\quad 1\le d<N,\quad a\in L_i,\quad b\in L_{i+d}.
$$

The remaining possible lengths are

$$
N+\sum_{i\in I}\ell_i,\qquad
I\subseteq\{0,\dots,N-1\},\quad |I|\equiv\tau\pmod 2,\quad \ell_i\in L_i,
$$

together with $2N$ only for $\tau=1$. The union of these sets is exactly the simple cycle spectrum.

**Proof.** Call the two rail edges between consecutive columns a seam. Fix a simple cycle. It crosses every column boundary an even number of times, so all seams have the same parity of usage. If this parity is odd, exactly one edge of each seam is used. Reading the cycle forward, in each column it either continues at the same terminal or switches rails along a simple terminal path. The columns are disjoint and each is visited at most once. Closing after one turn requires exactly $|I|\equiv\tau\pmod 2$ to offset the end identification. Conversely, every such selection of switches gives a simple cycle.

If seam usage is even and some seam is unused, cut open there. A cycle using rail edges spans a consecutive set of seams, using both edges of each and a terminal path in each end column. Both terminals in every intermediate column are saturated by rail edges, so the length is exactly the first formula. Conversely each $1\le d<N$ works in this way. The last case uses both edges of every seam. All terminals are saturated. The union of rail edges consists of two disjoint cycles in the parallel closure and one $2N$-cycle in the twisted closure. ∎

The finite simple cycles of the infinite strip have exactly the lengths in the sets $C_i$ and the first formula for arbitrary $d\ge1$. Cut outside the columns used by the cycle. Specifically, write $d=r+hp$ with $1\le r\le p,\ h\ge0$. Each fixed $i,r,a,b$ gives a one-sided arithmetic progression of difference $2p$, so the presence of a power in the infinite strip is decidable. Iterate doubling modulo $2p$ until a residue repeats and check the transient terms individually. If a recurring residue matches the initial term modulo $2p$, arbitrarily large powers occur in the progression. If the infinite strip contains a power cycle, all sufficiently large closures of both types retain it.

## A criterion for large closures

Suppose at least one $L_j$ contains two numbers differing by one or two. Other columns need only have a terminal path. Say that the terminal paths have **common parity** if some $\epsilon\in\{0,1\}$ satisfies $\ell\equiv\epsilon\bmod 2$ for every $\ell$ in every $L_i$.

**Theorem.** For all sufficiently large multiples $N$ of $p$, the closure $(N,\tau)$ is free of power cycles if and only if all three conditions hold.

1. The infinite strip has no power cycle.
2. All terminal paths have common parity and $N+\tau\epsilon$ is odd.
3. If $\tau=1$, then $N$ is not a power of two.

Sufficiency holds for every admissible $N\ge3$. Allowing a choice between closures, there are arbitrarily large power-cycle-free closures if and only if the infinite strip has no power cycle, terminal paths have common parity, and either $p$ is odd or $\epsilon=1$. Indeed, for odd $p$ take the parallel closure at odd $N$. For even $p$ and $\epsilon=1$, use the twisted closure with arbitrarily large even multiples $N$ of $p$ divisible by three.

**Proof.** Sufficiency follows directly from the full spectrum. For necessity it remains to show that a large closure has a power cycle winding once if terminal paths have mixed parity, or if they have common parity and $N+\tau\epsilon$ is even.

Group consecutive columns in batches of $b=2p$. Let $A$ consist of all extra lengths obtainable within a batch by switching in an even number of columns, choosing a terminal path independently in each selected column and summing their lengths. The empty selection gives $0\in A$, and $M=\max A=\sum_{i=0}^{b-1}\max L_i>b$. The equality follows by choosing a longest terminal path in every column since $b$ is even. Every terminal path has length at least one, and the small difference hypothesis gives a maximum of at least two in some column. Thus some other columns may consist of a single edge. If all columns had only terminal paths of length one, direct edges in consecutive columns would already give a 4-cycle.

Put $g=\gcd A$. Fix a terminal path in another column and alternately choose the two close lengths in column $j$. Both sums are in $A$, so $g\mid 2$. With mixed parity we can choose an odd and an even path in two distinct columns of the two periods, giving an odd sum and hence $g=1$. With common parity every element of $A$ is even, giving $g=2$.

A constant $K$ depending only on $A$ suffices for $q$ batches to attain every multiple of $g$ in $[K,qM-K]$. Indeed, in the additive group modulo $M$, nonnegative sums from $A$ cover all multiples of $g$, since the inverse of any element of a finite group is a nonnegative multiple of that element. For each such class fix an integer representative $z$ expressed as a sum of $h_z$ terms of $A$. Take $K\ge\max_z\{z,h_zM-z\}$. An integer $u$ of that class in the interval can be written $z+kM$ with $k\ge0$ and $h_z+k\le q$. Pad the sum to $q$ terms with $0\in A$.

For the parallel closure take $c=0$. For the twisted closure first reserve one fixed column and choose a terminal path there of length $c$. Take $q=\lfloor(N-\tau)/b\rfloor$ full batches from the remaining consecutive columns, going straight on the rails in all unused columns. Each batch still contains two full periods and gives the same $A$. Thus every integer in

$$
[\,N+c+K,\ N+c+qM-K\,]
$$

congruent to $N+c\bmod g$ occurs as the length of a cycle winding once. Since $M>b$, eventually the right endpoint exceeds twice the left endpoint, so the interval contains a power of two. For $g=1$ we can take that power directly. For $g=2$ we have $c\equiv\tau\epsilon\bmod2$, so the power is available when $N+\tau\epsilon$ is even. This proves necessity. ∎

## Two terminal path spectra

**Theorem.** On two doubly infinite unit-edge rails arrange crosspieces of two types $A,B$ in any order. Suppose every $A$ has terminal paths of lengths $a,a+e$ with $e=1$ or $2$, and every $B$ has a terminal path of length $b$. Every even $T>2\max(a+e,b)$ is then the length of a rectangle. Neither periodic order nor agreement of the other terminal lengths within each type is required.

**Proof.** Suppose $T=2n$ and no rectangle of length $T$ exists. Let $U,V$ be the two sets of column indices partitioning $\mathbb Z$. If only one type occurs, take a fixed terminal length $s$ of that type and two columns at distance $n-s$. Suppose both occur. For $s\in\{a,a+e\}$ put $d=n-s$ and $h=n-b$, both positive. Two $A$ columns at distance $d$ or two $B$ columns at distance $h$ would form the desired rectangle. Thus

$$
U+d,\ U-d\ \subseteq V,\qquad V+h,\ V-h\ \subseteq U.
$$

Successive translations give $U+(d-h)\subseteq U$ and $U-(d-h)\subseteq U$, so $U+d=U+h$. Then $U+d\subseteq V\subseteq U+h$ yields $U+d=V$. Comparing these equalities for $s=a,a+e$ gives $U+e=U$.

If $e=1$, the nonempty set $U$ fills the integer line. If $e=2$, nonemptiness of both types forces $U,V$ to be the two parity classes. Then $n-a,n-a-e,n-b$ are all odd or two crosspieces of one type give the rectangle. Thus $a,a+2,b$ have the same parity. Choose $s$ among the first two with $s+b\equiv T-2\bmod4$. The positive integer $(T-s-b)/2$ is odd, exactly a possible distance between an $A$ and a $B$ column. This gives a rectangle of length $T$, a contradiction. ∎

Thus even a nonperiodic mixture of two fixed terminal gadgets cannot make the infinite strip avoid powers if one type provides terminal lengths differing by one or two. Fixing any such power length $T$ in a periodic strip, all sufficiently large closures retain it.

### How long a finite strip suffices?

Let $T=2n$, $n>\max(a+e,b)$. Take an open strip of $N$ consecutive columns and require both crosspieces of the rectangle to be within it. **For every order of the columns, $N\ge 3n-1$ guarantees a rectangle of length $2n$.** The leading coefficient $3$ is optimal under these general assumptions.

Use the following finite-interval observation. Color an integer interval with $A,B$. Forbid the same-color distances $|d|,|d-e|$ for $A$ and $|h|$ for $B$, with distance zero forbidding that color. If the successive translations below stay in the interval, $i$ and $i+e$ have the same color. Indeed, for $i$ of color $A$ take the steps

$$ d,\quad -h,\quad -(d-e),\quad h. $$

The successive colors must be $B,A,B,A$. For $i$ of color $B$ take $h,-(d-e),-h,d$, also returning to the original color. A zero step forcing different colors at one position is already contradictory. This observation permits signed $d,h$.

Take $d=n-a, h=n-b$. In the absence of the rectangle the forbidden distances apply. The successive offsets from the start in the two sequences are $d,d-h,e-h,e$ and $h,h-d+e,e-d,e$. Since $1\le d-e<d\le n-1$ and $1\le h\le n-1$, these all belong to $[-(n-1),n-1]$. Hence on the middle interval $[n-1,2n-1]$ of $[0,3n-2]$ the coloring is periodic with period $e$. If it is constant, its $n+1$ positions suffice to realize a forbidden distance of that color. Otherwise $e=2$ and the colors alternate. Then $d,d-2,h$ must all be odd or there is a monochromatic rectangle in the middle interval. Choose $s$ from $a,a+2$ with $s+b\equiv 2n-2\pmod4$. The distance $(2n-s-b)/2$ is positive, odd and at most $n-1$, realized by two columns of different colors in the middle interval.

For sharpness of the leading coefficient, let $A$ consist of internally disjoint terminal paths of lengths two and four and $B$ of just one edge. For each $n\ge5$ take $n-4$ columns of $A$, then $n-1$ of $B$, then $n-4$ of $A$. All mixed rectangles have odd length. Within either $A$ run the distance is at most $n-5$ and between the runs it is at least $n$, avoiding all three possibilities $n-4,n-3,n-2$. The $B$ run cannot realize distance $n-1$. The only internal cycle length is six. Thus for arbitrarily large $n$ this actual strip of $3n-9$ columns has no $2n$-cycle. Interior vertices of crosspieces may have degree two.

### Local bound when the types share a terminal parity

Assume additionally that every $A$ provides a terminal path of length $u$ and every $B$ one of length $v$, with $u\equiv v\pmod2$. Put

$$M=\max(a+e,b,u,v).$$

**If $n>M$, every $n+10M+1$ consecutive columns contain a rectangle of length $2n$.** For two fixed types the optimal leading term drops from $3n$ to $n$. If every terminal length of either type is at most $D$, a rectangle in the open strip has length at most $2(N-1)+2D$, giving the converse estimate $N\ge n-D+1$.

Number the columns $0,\ldots,n+10M$ and suppose the rectangle is absent. Put $c=(u+v)/2$. For $0\le i\le10M$ the columns $i$ and $n+i-c$ must have the same color, since otherwise crosspieces of lengths $u,v$ give length $2n$. Their distance $n-c$ is positive. This creates shorter forbidden distances on $[0,10M]$. For $s\in\{a,a+e\}$ two $A$ positions cannot be at distance $|c-s|$. Otherwise write the positions as $i,j=i+c-s$, interchanging them as needed. Position $n+j-c=n+i-s$ has the same color as $j$ and forms the desired rectangle with $i$. Similarly $B$ positions cannot be at distance $|c-b|$.

Apply the finite-interval observation with $d=c-a,h=c-b$. Each translation has absolute size at most $M$ and each intermediate offset is at most $4M$ in absolute value. Thus the middle interval $[4M,6M]$ has period $e$. A constant color would violate its forbidden distance. Otherwise $e=2$ and the colors alternate. The forbidden distances are all odd, so $a,a+2,b$ have the same parity. Now $c_0=(a+b)/2$ and $c_0+1=(a+2+b)/2$ are both available half-sums of different-color terminal lengths. Substituting each for $c$ shows that column $i$ has the same color as $n+i-c_0$, and that $i+1$ also has the same color as $n+i-c_0$. Two adjacent middle positions give a contradiction. The proof also places the two ends in $[0,10M]$ and $[n-M,n+10M]$ respectively.

If the crosspieces come from two leaf blocks of a minimum-order counterexample with a cut vertex, split their unique degree-two roots. Terminal paths are precisely the paths obtained by opening cycles through the root. Deleting the root leaves at most two degree-two vertices and all other degrees at least three. The bipartite reduction lemma gives an odd cycle. Two disjoint paths from the terminals to that odd cycle give terminal paths of both parities. Adding the terminal edge makes the graph 2-connected, so the rooted path theorem of Gao, Huo, Liu and Ma also gives terminal lengths differing by one or two. Extending both ends to the split root adds two steps to each, preserving differences and parities. Thus the two types have a common parity available and $M$ is at most the order of the larger leaf block. Here rectangles are simple cycles of the assembled graph. [Bipartite reduction and leaf-block terminal paths](../chapters/reductions.en.md#sec-6-8) · [Rooted path theorem 3.1](https://arxiv.org/pdf/1904.08126)

## An odd-period example with difference two

Let $A_0\subset\mathbb Z/127$ be the 15-element set in the earlier two-rail construction, and $E=\{1,2,4,8,16,32,64\}$ the residues of powers of two. The set satisfies $A_0-A_0=\mathbb Z/127$ and $A_0+A_0+\{0,1,2\}$ is disjoint from $E$. Let $S=2A_0$ denote dilation by two. Since $2E=E$, we have $S-S=\mathbb Z/127$ and $S+S+\{0,2,4\}$ disjoint from $E$. [The 15-element set and verification code](eg64-width-two-cycle-spectrum.zh.md)

For each column class $i$ choose $a_i,b_i\in S$ with $b_i-a_i=4i\bmod127$. Take the unique even $r_i$ among $600,602,\ldots,852$ congruent to $a_i+2i$. Use two internally disjoint paths of lengths $r_i,r_i+2$ for this column. Both lengths are in $(512,1024)$, and the sole internal cycle length $2(r_i+1)$ has an odd factor greater than one. The rectangle on columns $i<j$ has length congruent to $a_i+b_j+\delta$ for $\delta\in\{0,2,4\}$. Thus the infinite strip has no power cycle, and neither does its parallel closure on $N$ columns for any $N\equiv127\bmod254$.

Internal vertices of the crosspieces in these examples have degree two. Suppose instead each column comes from splitting a vertex of a 2-connected power-cycle-free terminal block $B_i$ by dividing its incident edges into two nonempty groups attached to new terminals. One must also check that $L_i$ accounts for all actual terminal paths and every internal vertex has degree at least three in $B_i$. If the original block has just one degree-two vertex, it must be split or its degree separately checked. Under these assumptions each rail vertex has two rail edges and at least one column edge. After deleting one rail vertex the other rail vertices remain connected via other columns. After deleting an internal vertex every remaining component of that column contains a terminal, since identifying the terminals recovers $B_i$ and its deletion of that vertex is connected. Hence each closure is 2-connected and has minimum degree at least three. The criterion then decides whether this family can yield arbitrarily large 2-connected counterexamples. Obtaining periodic columns meeting the criterion from an arbitrary hypothetical counterexample remains open.
