# Tightness of shortest chord spans on even cycles

[中文原文](eg64-even-cycle-tight-numeric-spans.zh.md) · [Catalogue](../library.en.md#n120) · [Lean scope](../lean.en.md)

> Written and computational evidence. No complete Lean proof is claimed.

Let $C_i$ be an even cycle of length $n_i$ in a finite simple graph $G_i$, with $n_i\to\infty$. For $v\in V(C_i)$ let $\sigma_i(v)$ be the minimum span on $C_i$ of a chord from $v$. Its other end must be on $C_i$. Put $\sigma_i(v)=\infty$ if there is no chord.

**Theorem.** Suppose that for every $\varepsilon>0$ there is an integer $w$ independent of $i$ such that

$$\limsup_{i\to\infty}\frac{1}{n_i}\big|\{v\in V(C_i):\sigma_i(v)>w\}\big|<\varepsilon.$$

Then for all sufficiently large $i$, the cycle $C_i$ together with its chords contains a simple cycle of power-of-two length. The original graphs may have arbitrary maximum degree and the number of chord spans may grow with $i$. The hypothesis allows $o(n_i)$ cycle vertices to have no chord at all and the mean shortest span to tend to infinity.

In particular, in any such sequence without power cycles, there are a subsequence $i_j$, a constant $\delta>0$ and $w_j\to\infty$ such that at least $\delta n_{i_j}$ vertices of $C_{i_j}$ have no chord of span at most $w_j$. Indeed failure of tightness gives $\varepsilon>0$ such that the limsup is at least $\varepsilon$ for every fixed $w$. Set $w_j=j$, then choose increasing $i_j$ and take $\delta=\varepsilon/2$. The constant $\delta$ may depend on the sequence.

Suppose a subsequence has no power cycles and still denote it by $C_i$. Number each cycle in order. At every vertex with a chord choose a shortest one and label the vertex by the signed shortest displacement to its partner. Fix one sign for a diametrical chord and mark a vertex with no chord by a star. We use only the undirected union of the selected chords. The choices need not be mutual.

## Every finite segment occurs many times on the original cycles

Take a diagonal subsequence on which the number of occurrences of each finite integer word around the cycle divided by $n_i$ has a limit. Count by the first position and allow occurrences across zero. By tightness some one-letter integer word has strictly positive limiting frequency. Given a chosen word of limiting frequency $\rho>0$, take $b$ such that the proportion of labels of absolute value greater than $b$ or equal to a star has limsup below $\rho/4$. Among occurrences of the word, the sum of the frequencies with a bad left or right neighbor is at most twice the bad-label frequency. Thus some pair of left and right labels of absolute value at most $b$ gives an extended word of positive limiting frequency. Repeatedly extend at both ends to obtain a bi-infinite integer word. Each finite factor has positive limiting frequency on the original cycles because it lies in some chosen extension.

At each position $x$ of the integer path add the edge $x(x+t)$ specified by its label $t$. This gives a simple graph with a chord of finite integer span incident to every vertex. A chord in a finite construction may have been chosen at its opposite end. Simply include the choosing endpoint of each used chord in the word. Thus each such construction occurs linearly many times on the original cycles.

## The common divisor of all savings on the integer path

On any finite integer interval compare the straight path between the endpoints with a simple path between them staying inside the interval. The saving is the length of the former minus the latter, a nonnegative integer. Let $g$ be the greatest common divisor of all such savings. Each chord of span $a\ge2$ gives positive saving $a-1$, so $g\ge1$ and every span is one modulo $g$.

**Lemma.** If every vertex of the integer path is incident with a finite-span chord, then $g\in\{1,2\}$.

Take two strictly crossing chords $[x,x+a]$ and $[y,y+b]$ with $x<y<x+a<y+b$. Traverse the first chord, walk backwards to $y$, then traverse the second. The saving is $b-a+2(y-x-1)$. Thus for $p=g/\gcd(g,2)$ the right starting vertex of crossing chords is congruent modulo $p$ to the left starting vertex plus one.

If $p\ge3$, take an inclusion-minimal chord $[x,x+a]$. Every chord at a strict interior vertex must strictly cross it, since otherwise its interval lies strictly inside $[x,x+a]$. An outgoing chord to the right starts at $x+1$ modulo $p$. One entering from the left starts at $x-1$ modulo $p$, hence ends at $x$ modulo $p$. But $a\ge2$ and $a\equiv1\pmod p$, so $x+2$ is a strict interior vertex in neither class. Thus $g\in\{1,2,4\}$.

If $g=4$ then all spans are odd and the starting vertices of crossing chords have opposite parity. Given the start $i$ of any chord, $i+1$ cannot end another chord. Otherwise the two chords have the form $[i,v]$ and $[u,i+1]$ with $u<i<i+1<v$ and $u\equiv i\pmod2$, a contradiction. Since $i+1$ also has a chord, it must start one. Repeating up to the end of the original chord gives a contradiction, proving the lemma. ∎

Choose finitely many positive savings $d_1,\ldots,d_t$ whose gcd is already $g$, retaining for each a witness interval and an endpoint path. Nonnegative integer combinations of these savings contain every sufficiently large multiple of $g$. After division by $g$, take any generator as modulus. Nonnegative sums of the others cover every residue class, since in a finite group a negative multiple can be represented by a nonnegative one. Fix a nonnegative sum in each class and successively add the chosen modulus.

## Shortest paths and an interval of lengths on the original cycle

Fix $\varepsilon=10^{-5}$. By tightness choose $w\ge2$ such that for large $i$ at most $\varepsilon n_i$ vertices have no selected chord of span at most $w$. Let $s=10^4(w+1)$. Partition the cycle into $k=\lfloor n_i/s\rfloor$ disjoint windows of $s$ to $2s$ vertices with one cycle edge between consecutive windows. Within each keep all path edges and the selected chords of span at most $w$ lying entirely in the window. We may take $n_i>4s+2w$. The total number of vertices of degree below three in the windows is at most $2wk+\varepsilon n_i$, since at distance at least $w$ from both ends any selected short chord remains inside.

In a window of $s'$ vertices with $t'$ vertices of degree below three, the distance $D$ between its ends satisfies $s'-2D\ge(s'-2-t')/35-5t'$. This is the block distance bound for graphs without power cycles, allowing arbitrary maximum degree. The proof and finite verification through order 26 are in the [distance lemma of the short-chord density theorem](eg64-hamiltonian-short-chord-density.zh.md). Let $l$ be the cycle length using shortest paths in every window and all inter-window edges. As $(5+1/35)/2<3$, the estimate gives $D+1\le17s'/35+3t'+2$ term by term, hence

$$l\le\left(\frac{17}{35}+3\varepsilon+\frac{6w+2}{s}\right)n_i<0.49n_i.$$

Set $T=n_i-l$. The sum of maximum savings in the windows is $T>0.51n_i$, and each individual maximum is at most $2s$.

Choose a sufficiently large multiple $K$ of $g$, independent of $i$, such that every multiple of $g$ in $[K,K+4s]$ is a nonnegative integer combination of the $d_j$. Fix one representation for each of these finitely many values. For each witness reserve the maximum number of copies needed in any representation. As every witness has positive limiting frequency on the original cycles, for large $i$ there are enough copies with mutually disjoint intervals. Each chosen interval rules out only boundedly many starts of the other fixed-length patterns, and only a fixed number of copies is required. Thus all multiples of $g$ in $[K,K+4s]$ are attainable. A witness chord can have span greater than $w$, but the length of each witness is fixed.

Mark all original windows meeting the witness intervals. Their total number of vertices is at most a constant $B$ independent of $i$, since the number and lengths of the witnesses are fixed. Traverse the marked windows along the original cycle except for the chosen endpoint paths in the witness intervals. In each unmarked window independently take the original path or the shortest one. All replacements stay within their intervals and concatenate to a simple cycle.

Group the maximum savings of unmarked windows into groups of at most $g$ terms with each group sum divisible by $g$, leaving at most $g-1$ terms. Among any $g$ terms two of the $g+1$ prefix sums agree modulo $g$. Remove the intervening group and continue. Each group saves at most $2sg\le4s$. Starting with all multiples of $g$ in $[K,K+4s]$, each group can independently be taken in full or omitted, so the attainable multiples extend without gaps in steps of $g$. The sum of all groups is at least $T-B-2s$, since only the marked windows and at most one leftover term can lose the original maximum savings. For all sufficiently large $i$, every even integer from $K$ to $T-B-2s$ is therefore an actual saving.

As $n_i$ is even, every even integer in $[l+B+2s,n_i-K]$ is a simple cycle length. The parameters $K,B,s$ are fixed before increasing $n_i$ and $l<0.49n_i$. For sufficiently large $i$ the upper endpoint is at least twice the lower one, so this interval contains a power of two, a contradiction. ∎
