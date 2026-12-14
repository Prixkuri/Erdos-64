# Matchings of two cycles whose graphs have small doubling

[中文原文](eg64-cycle-permutations-with-small-doubling.zh.md) · [Catalogue](../library.en.md#n072) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Orient the red and blue cycles and number each by $\mathbb Z/n$. Match red vertex $x$ to blue vertex $f(x)$ for a permutation $f$. Put $S=\{(x,f(x)):x\in\mathbb Z/n\}$, taking sumsets in $(\mathbb Z/n)^2$.

**Theorem.** For every $K\ge1$ and positive integer $m$ there are $\epsilon,\eta>0$ and positive integers $L,N$ with the following property. For $n\ge N$, if $m$ sets $A_i\subseteq S$ together cover at least $(1-\epsilon)n$ matching points and each satisfies $|A_i+A_i|\le K|A_i|$, then for some power of two $D\le L$ the graph has at least $\eta n$ pairwise vertex-disjoint $D$-cycles. This applies in particular when the entire graph of the matching satisfies $|S+S|\le Kn$.

First fix a set of matching edges $A$ with $|A|\ge\delta n$ and $|A+A|\le K|A|$. Use the two ends of one of its edges as origins on the cycles so that $0\in A$. Let $P_0$ be its red projection. Choose a maximal family of pairwise disjoint translates $P_0+t_i$ starting with $t_1=0$. There are at most $1/\delta$ translates and maximality gives $\bigcup_i(P_0-P_0+t_i)=\mathbb Z/n$. Thus the partial matching extends to a total function $f$ with graph contained in $\bigcup_i(A-A+(t_i,0))$. Existing points already lie in $A-A$. For each missing red coordinate choose any point of the union having that coordinate. Similarly on blue extend the inverse partial matching to a total function $g$. They are still inverse on the matching points of $A$, and $f(0)=g(0)=0$. Origins can be chosen separately for each set.

Each total function graph has sumset size at most $\delta^{-2}|2A-2A|\le\delta^{-2}K^4 n$. For the last bound choose a nonempty $V\subseteq A$ minimizing $\lambda=|V+A|/|V|$, so $\lambda\le K$. For any finite set $J=\{t_1,\dots,t_h\}$ form $V+J$ in that order and let $V_i$ be the new points in translate $i$ shifted back by $-t_i$. In forming $V+A+J$, step $i$ adds at most $|V+A|-|(V\setminus V_i)+A|\le\lambda|V_i|$ points, since the points subtracted after translation by $t_i$ are covered by earlier steps. Summing gives $|V+A+J|\le\lambda|V+J|$. Set $J=A$ to get $|V+2A|\le K^2|V|$. Fix a representation $d=x_d-y_d$ for each $d\in 2A-2A$. The map $(d,v)\mapsto(x_d+v,y_d+v)$ injects $(2A-2A)\times V$ into $(2A+V)^2$. Hence $|2A-2A|\le K^4|V|$.

We now work with any total function with $f(0)=0$ whose graph has sumset size at most $K'n$, then take $K'=\delta^{-2}K^4$. Small doubling restricts $f(x+y)-f(x)-f(y)$ to boundedly many values.

## A common error set for all steps

For each residue $c$ let $H_c=\{f(u)+f(c-u):u\in\mathbb Z/n\}$. The sum of the sizes equals the sumset size of the function graph. Thus at most one third of the fibers have size greater than $3K'$. For each $a$ choose $c$ with $|H_c|,|H_{c+a}|\le3K'$. Subtract $f(x)+f(c-x)$ from $f(x+a)+f(c-x)$ to obtain

$$
D_a=\{f(x+a)-f(x):x\in\mathbb Z/n\}\subseteq H_{c+a}-H_c,
\qquad |D_a|\le C=\lfloor9(K')^2\rfloor .
$$

Write $E=D_1-D_1$. When $x$ increases by one the change in $f(x+a)-f(x)$ belongs to $E$. Thus $D_a$ is connected in the graph with step set $E$, and each point is at most $C-1$ steps from $f(a)$. Let $U$ consist of sums of at most $C-1$ elements of $E$, including the empty sum. Its size is bounded in terms of $K'$ alone and

$$ f(x+a)-f(x)-f(a)\in U\qquad(x,a\in\mathbb Z/n). \tag{1} $$

## Two limits for fixed steps

Consider a sequence of total functions with $n_j\to\infty$, using $j$ to index finite graphs. Pass to a subsequence and label the elements of $D_{1,j}$ as $d_{1,j},\ldots,d_{q,j}$ for fixed $q\le C$. Let $\phi_j:\mathbb Z^q\to\mathbb Z/n_j$ map the standard basis to these $d_{i,j}$. A fixed finite word set $P\subset\mathbb Z^q$ satisfies $U_j=\phi_j(P)$, taking all sums of at most $C-1$ differences of basis vectors. Write $\|u\|_{n_j}$ for circular distance from $0$ to $u$.

Diagonally extract over the countably many $w\in\mathbb Z^q$ so that $\|\phi_j(w)\|_{n_j}$ is eventually constant or tends to infinity. The former words form a subgroup $B$. Let $\Gamma=\mathbb Z^q/B$. For each fixed integer $k$, $f_j(k)$ is a sum of $|k|$ signed unit increments, including when $k<0$. By another diagonal extraction it eventually equals $\phi_j(w_k)$ for a word independent of $j$, with $w_0=0$. Write $F(k)=[w_k]\in\Gamma$. By (1),

$$F(k+l)-F(k)-F(l)\in [P] \qquad (k,l\in\mathbb Z). \tag{2}$$

Indeed, for fixed $k,l$ some $p\in P$ realizes the equality infinitely often, so $w_{k+l}-w_k-w_l-p\in B$.

Quotient by the finite torsion subgroup of $\Gamma$, identify the free part with $\mathbb Z^r\subset\mathbb R^r$ and denote the projection by $\bar F$. Let $M$ bound the error norm in (2) in this space. For each $k$ successive terms of $2^{-m}\bar F(2^mk)$ differ by at most $2^{-m-1}M$. The limit $T(k)$ exists and $\|\bar F(k)-T(k)\|\le M$. Divide (2) at $2^mk,2^ml$ by $2^m$ and pass to the limit to get $T(k+l)=T(k)+T(l)$. Thus $T(k)=kv$ with $v=T(1)$.

This has the following consequences for tracks. Take a rooted local limit of the oriented cycles with their matching and the sets to which each matching edge belongs. Call each monochromatic bi-infinite path of the limit a track. For now consider only contacts through the current set $A$.

* If $v=0$, each red track meets only finitely many blue tracks via $A$, at most the number of representatives below. In this case $\bar F(k)$ stays in a fixed bounded set and the torsion subgroup is finite, so $F(\mathbb Z)+[P]$ is finite. Choose one representative word $t$ of each class. For fixed $k$ and every $x$, (1) writes the blue displacement $f_j(x+k)-f_j(x)$ as $\phi_j(w_k+p)$ for $p\in P$. Its circular distance to the corresponding $\phi_j(t)$ is bounded in $j,x$ by a bound that may depend on $k$. If a limiting red track had more distinct blue neighbors than representatives, choose finitely many red offsets $k$ from a common red origin reaching these tracks via $A$. In finite graphs two partners have the same representative and therefore bounded blue distance. Fix this pair among the finitely many choices to contradict their separation onto different limiting blue tracks.
* If $v\ne0$, some $k_0$ gives, for each fixed $|k|\ge k_0$,

$$\min_x\|f_j(x+k)-f_j(x)\|_{n_j}\longrightarrow\infty . \tag{3}$$

  Indeed $\bar F(k)$ is within $M$ of $kv$ and the free projection of $[P]$ is bounded. For large enough $|k|$ all $w_k+p$ lie outside $B$. Finiteness of $P$ and (1) give (3). Thus in the limit no two vertices at least $k_0$ steps apart on a red track can meet the same blue track through $A$. Each pair has a fixed red distance and a common blue track would give a fixed finite blue distance as well.

These statements follow from uniform finite graph bounds on each fixed-radius local sample and apply simultaneously to the tracks in the root component. The inverse extension $g_j$ has the same sumset bound, so along the same subsequence it also satisfies one of these alternatives.

## Finitely many neighboring tracks and four rows of lattice points

If the theorem fails, choose graph $j$ with $n_j\ge j$, $|\bigcup_{i=1}^m A_{i,j}|\ge(1-1/j)n_j$ and the doubling condition in every set, but fewer than $n_j/j$ disjoint $D$-cycles for each power of two $D\le j$. Pass to a subsequence with convergent set proportions and drop the sets with limit zero. Each remaining set eventually has a fixed lower density bound $\delta>0$. Perform the two extensions and the subsequence steps above for every such set. Choose a uniform root, keeping track colors, orientations and all set memberships of the matching edges. Take a rooted local distributional limit. It is invariant under moving the root forward or backward along the track or across the matching edge. In any fixed root ball the probability of encountering an edge uncovered by all remaining sets tends to zero. Hence almost surely every matching edge of the limiting root component is covered. Also almost surely there is no finite power cycle in the limit. Indeed in the finite graph a maximal disjoint family at any fixed power length $D$ hits all $D$-cycles in fewer than $Dn_j/j$ vertices. Degrees are three, so the probability of the root lying within any fixed radius of these vertices tends to zero. Increase that radius by $D$ to cover all $D$-cycles at a given distance from the root.

For any remaining $A$, suppose one direction has vector zero and the other has nonzero vector. Each track $R$ on the former side meets at most $b$ opposite tracks via $A$, where $b$ is the fixed number of representatives. By (3) on the other side each opposite track has at most $k_0$ vertices matched through $A$ to $R$. Thus $R$ has at most $bk_0$ contacts of this set. This contradicts its positive density. Conditional on the root being on that side, horizontal shift invariance gives at least $\delta t$ expected contacts in the first $t$ steps. If every remaining set has zero vectors both ways, each track on either side meets only finitely many opposite tracks through each set, hence finitely many in total. By the [finite neighboring tracks corollary for stationary matchings](eg64-zero-density-neighbour-rails.zh.md) the limit has a finite power cycle with positive probability, again a contradiction. It remains to treat some positive-density set $A$ with nonzero vectors both ways.

Choose positive integers $W,H$ at least the respective thresholds in (3) for $f,g$. In graph $j$ choose $X,Y\in\mathbb Z/n_j$ independently and uniformly. Suppress $j$ below. At lattice site $(i,l)$, if blue coordinate $Y+Hl$ and red coordinate $X+Wi+g(Y+Hl)$ are both retained endpoints, record the error

$$ e(i,l)= f(X+Wi+g(Y+Hl))-f(X+Wi)-(Y+Hl)\in U . $$

This uses $f(g(Y+Hl))=Y+Hl$ and (1). Leave other sites blank. Retention here concerns only $A$. The nonblank probability is $(|A|/n)^2\ge\delta^2$, since $Y$ is uniform and conditional on $Y$, $X$ remains uniform. Label the different values of $U$ as colors, with uniformly bounded color count. Pass to a subsequence on which the color distributions in finite lattice windows converge. Uniformity of $X,Y$ makes the limit invariant under lattice translations. Some fixed nonblank color has positive probability at the origin. Mark just that color. By the [four-row lattice lemma and its simple cycle construction](eg64-cycle-permutations-covered-by-modular-lines.en.md), with horizontal red step $W$, vertical blue step $H$ and unit cost for switching layers, some fixed route in a fixed finite window has positive probability of marks at all its required sites and gives a simple cycle of fixed power length $D$. The lemma needs only stationarity of the marks and positive marking probability at the origin.

Back in a finite graph let $e_*$ be the error represented there by this color. At each required mark the coordinates

$$ R(i,l)=X+Wi+g(Y+Hl),\qquad B(i,l)=f(X+Wi)+Y+Hl+e_* $$

are joined by an actual matching edge. Red steps in a row have length $W$ and blue steps in a column have length $H$. Horizontal red arcs of different rows in the fixed window are disjoint. Otherwise $g(Y+Hl)-g(Y+Hl')$ would have bounded circular norm while $H|l-l'|$ reached the threshold for $g$, violating (3). Likewise (3) for $f$ separates vertical blue arcs of different columns. Within each row or column a finite segment embeds in order since $n_j\to\infty$. This includes the interior vertices of long segments, so the lattice cycle really is simple in the finite graph.

Eventually at least $p n_j^2$ starting pairs realize the cycle for fixed $p>0$. For a specified red vertex at a fixed position on the cycle, given $Y$ its coordinate equation uniquely determines $X$, including for interior vertices of a $W$-step red segment. Likewise at a blue position, given $X$ the equation determines $Y$. Thus any vertex occurs for at most $Dn_j$ starting pairs and choosing a cycle excludes at most $D^2n_j$ pairs. Greedy selection gives at least $p n_j/D^2$ disjoint $D$-cycles, a contradiction. This proves the theorem.

The condition includes examples where finitely many primitive modular lines cannot cover a positive proportion of matching points. For prime $p$ take $n=p^2$, write $x=u+pv$ with $0\le u,v<p$ and define $f(x)=v+pu$. The graph points are $u(1,p)+v(p,1)$, so $|S+S|\le(2p-1)^2<4n$. Any primitive line $Ax+By=C\bmod p^2$ reduces modulo $p$ to a nontrivial equation $Au+Bv=C\bmod p$ and hence covers at most $p$ graph points. The fraction covered by any fixed number of lines tends to zero with $p$.

The single-function classification also gives a necessary condition. If a sequence of matched cycles has only sublinear disjoint packings at each fixed power length, then along a subsequence one can choose a positive-proportion subset $T_n$ of the matching graph with $o(n^3)$ ordered quadruples satisfying $x_1+x_2=x_3+x_4$. See [A low additive energy subset for two matched cycles](eg64-low-energy-subsets-of-cycle-permutation-matchings.zh.md).
