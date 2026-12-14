# Short power cycles with adjustable turns in graphs of high average degree

[中文原文](eg64-dense-graphs-with-turn-intervals.zh.md) · [Catalogue](../library.en.md#n109) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $R$ be a finite simple graph on $n$ vertices. Assign to each turn $u,v,w$ (distinct neighbors $u,w$ of $v$, with the two directions equivalent) an integer interval $[a,b]\subseteq[0,W]$, where $W\ge1$. On a simple quotient cycle take an allowed value at each turn and sum them. For an actual expansion by pieces, include one edge between pieces in each turn contribution and assume choices at distinct sites of the cycle are independent. Choosing one terminal path in each of distinct pieces ensures simplicity of the expansion. For a quotient cycle $C$ let $A(C),B(C)$ be the sums of the lower and upper endpoints and $T(C)=(A(C)+B(C))/2$.

**Theorem.** Given $0<\eta\le1$ there are constants $d_0,K$ depending only on $\eta$. If $R$ has average degree at least $d_0$ and every simple cycle satisfies

$$B(C)-A(C)\ge\eta W|C|,$$

then some simple quotient cycle attains a power of two $4\le P\le KW\log_2(2n)$. The threshold $d_0$ does not depend on maximum degree, girth, number of pieces, $W$ or the individual costs of turns.

There is also an existence theorem for arithmetic progressions under the same width condition. If the allowed values at each turn are the full progression from $a$ to $b$ of common difference $q=2^s$, allowing $a=b$, then average degree above $d_1(\eta,q)$ suffices for a power length. The choice of cycle can automatically ensure the needed congruence. If in addition every simple quotient cycle has lower endpoint $A(C)$ divisible by $q$, the same $O_{\eta,q}(W\log(2n))$ length bound holds.

## Alternating orders in a balanced subdivision

First prove existence for the progression version. Let $\epsilon=\eta/100$ and $K_0=\lceil100q/\eta\rceil$. By the [Liu–Montgomery balanced subdivision theorem](https://arxiv.org/abs/2010.15802), above an average degree threshold depending just on $t$ the graph contains a subdivision of $K_t$ with each arm having the same number $\ell\ge1$ of edges. Choose any linear order of its branch vertices. We will take $t$ sufficiently large in terms of $\eta,q$ alone.

For each arm, divide the sum of midpoints of its internal turns by $W\ell$ and put it in a bin of width $\epsilon$. Also record the sum of the lower endpoints of these turns modulo $q$, giving a color for this pair of branch vertices. An arm without internal vertices has sum zero. For each ordered triple $x<y<z$, look at the turns between the two incident arms to the other vertices at the smallest branch vertex $x$ and at the largest $z$. Bin their two midpoints after dividing by $W$ and record both lower endpoints modulo $q$. The numbers of colors depend only on $\eta,q$. By finite Ramsey first take a sufficiently large set homogeneous on pairs and then a set in it homogeneous on triples. We obtain at least $4K_0+2q$ branch vertices homogeneous for both colorings.

Take $2k$ such vertices and divide them into the smaller $k$ and larger $k$. Go around a cycle of the complete graph alternating between these sets. Each vertex is a local minimum or maximum compared with its two cycle neighbors, with $k$ of each. In the subdivision we obtain a simple cycle $C_k$ of exactly $2k\ell$ steps. Let $x$ be the left endpoint of the common arm bin and $y_-,y_+$ those of the two branch turn bins. Put

$$\lambda=x+\frac{y_-+y_+}{2\ell}.$$

Then $0\le T(C_k)/(2kW\ell)-\lambda\le2\epsilon$. Each turn midpoint is at most $W$ and the cycle midpoint is at least half the total width, so $\eta/2-2\epsilon\le\lambda\le1$. If the three lower endpoint residues are $r,r_-,r_+$, then $A(C_k)\equiv k(2r+r_-+r_+)\pmod q$.

Take the least power of two $P$ at least $2K_0\lambda W\ell$ and then the least multiple $k$ of $q$ at least $P/(2\lambda W\ell)$. We have $K_0\le k\le2K_0+q$ and $P\ge\max(4,q)$. The difference between the midpoint and $P$ is at most $(4\epsilon k+2q)W\ell<\eta kW\ell$, the latter a lower bound on half the width. Since $q$ divides $k$, we have $P\equiv A(C_k)\pmod q$. The sum of independent progressions fills the entire interval in that residue class, so $P$ is attainable.

## Bounding the power length on a logarithmic scale

First take $q=1$ and let $d$ denote the average degree needed above, increased if necessary to $d\ge4$. In a graph of average degree at least $32d$, take a maximum cut and delete vertices of degree less than $4d$ in the bipartite graph of cut edges. This leaves a nonempty bipartite graph $J$ of minimum degree at least $4d$. Run breadth-first search from one vertex and take the first closed ball with $|B_r|\le2|B_{r-1}|$, where $1\le r\le1+\log_2 n$. All edges meeting the preceding ball lie in $B_r$, giving at least $2d|B_{r-1}|\ge d|B_r|$ edges there. Edges join consecutive layers. Summing the sizes of consecutive pairs of layers counts each vertex at most twice. Hence the graph $J_0$ between some two consecutive layers has average degree at least $d$. Its shallower layer cannot consist of the breadth-first root alone.

Take the least power of two $P$ at least $(8r+16)W/\eta$. If $J_0$ has a simple path with both ends in the shallow layer and sum of internal turn midpoints at least $P$, start at one end recording the prefix sum of internal midpoints after each two steps. Successive records increase by at most $2W$, so we can stop in $[P,P+2W]$. The tree path joining these ends has length at most $2r$ and all its internal vertices are shallower than the shallow layer. Closure gives a simple cycle $C$ with midpoint in $[P,P+(2r+3)W]$. Since $|C|\ge P/W$ its half-width is at least $\eta P/2$, sufficient to attain $P$ itself.

In the absence of such a path use the existence theorem above in $J_0$. Deleting one deep-layer vertex from the resulting simple quotient cycle leaves a path with both ends in the shallow layer. The only cycle turns removed are at that vertex and at the two new ends. Thus $T(C)<P+3W$. Every realizable length is at most $B(C)\le2T(C)$, giving the desired upper bound. For fixed $q>1$ when all cycle lower endpoints are divisible by $q$, simply take $d=d_1(\eta,q)$ and require the target $P$ also to be at least $q$. Both branches have the required residue.

The contributions at different turns may vary greatly, but the actual allowed choices must be simultaneously realizable on one simple cycle. General minimum degree three alone has yet to supply a quotient graph meeting the average degree and width hypotheses.
