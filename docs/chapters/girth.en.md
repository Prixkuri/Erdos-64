# §4 · Even girth, fixed girth and treewidth

[中文](girth.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§1–3](short-cycles.en.md) · [§5 →](constructions.en.md)

> Lean proves Theorem 4 and the main fixed ordinary-girth and linear packing results of §4.5. Prescribed lengths and §§4.6–4.8 have partial coverage.

## Theorem 4. A doubly logarithmic even-girth condition

**Theorem 4.** There are absolute constants $C>0,n_0$ such that for every $n\ge n_0$, a finite simple $n$-vertex graph $G$ of minimum degree at least three with no even cycle of length at most $C\log_2\log_2 n$ has a simple cycle of length $2^k$, $k\ge2$. Short odd cycles are allowed and the maximum degree may grow with $n$. The argument is independent of the half-girth path condition in Theorem 1 and the hexagon classification in §3. [Original argument](../notes/high-even-girth.zh.md)

The [full proof of Theorem 4](../theorem-4.en.md) constructs $Z,J$ and the lifting multiplier from $G$, proves a spectral lower bound on directed edges and a moment bound on fibers, and counts a positive number of collision-free walks. It ends with a simple cycle in $G$. It gives the explicit choice $n_0=2^{2^{400}}$ and finite checks on three graphs.

<a id="sec-4-1"></a>

### 4.1. Separating triangles at vertices of arbitrary degree

Take an integer $L\ge5$, to be chosen later, and suppose that $G$ has no even cycle of length at most $4L+4$. Retain an edge-minimal spanning subgraph of minimum degree at least three. Every edge now has at least one end of degree three. Hence vertices of degree at least four form an independent set and there are at most $3n$ edges. Work in this subgraph. Two triangles sharing an edge give a 4-cycle, so a cubic vertex lies in at most one triangle. A vertex of higher degree may belong to arbitrarily many.

- Contract each triangle with three cubic corners to a cubic vertex $T$. Its ports inherit the three external edges.
- For a triangle $hxy$ with a single high-degree corner $h$, replace the low corners $x,y$ by a cubic **petal** $p$. It inherits two real external edges and receives a virtual edge to $h$. If $h$ originally had degree $d$ and belonged to $s$ triangles, it now has $d-s$ ports, where $2s\le d$. Only $d=4,s=2$ can reduce its degree to two. In that case suppress $h$ and join the two petals by a virtual edge. Denote the remaining uncontracted original vertices by $U$.

Every real edge keeps its identity and both original ends. It cannot become a loop, since any distinct low corners in the same contracted block were already joined by a triangle edge. Virtual edges also have distinct ends. For now allow parallel edges in the base $F$. Let $n_T,n_P,n_U$ count all-low triangles, petals and retained anchors, and let $s_2$ count suppressed high-degree vertices. Distinct low corners are used at most once, and each suppressed vertex owns two petals. Thus

$$
n=3n_T+2n_P+n_U+s_2,\qquad 2s_2\le n_P,\qquad n\le 3|V(F)|.
$$

All $T$ vertices and petals have three ports and retained anchors have degree at least three. Hence $2m\ge3|V(F)|\ge n$, where $m=|E(F)|$. Contraction, replacing two triangle edges by one ordinary virtual edge and suppressing a bivalent vertex never increase size, so $m\le3n$.

**Lifting base cycles.** Fix a simple base cycle $C$ of length $t$, temporarily allowing a digon formed by distinct parallel edges. Keep the real edges it uses in cyclic order. The table gives routes between consecutive real edges and the increments relative to $t$. A double-petal edge and its two petals count as a single group. Here $x$ is the low corner actually used and $y$ is the other corner of the petal.

| Passage of $C$ | Connection in the original graph | Increments |
| --- | --- | --- |
| Two different corners of $T$ | The edge between them or a detour via the third corner | $1,2$ |
| Both real ports of one petal | Use $xy$ | $1$ |
| A real port and the ordinary virtual edge to the high anchor $h$ | Use $xh$ or $xyh$ in either direction | $0,1$ |
| A double-petal virtual edge, with low corners $x',y'$ on the other side | Use $xhx'$, optionally replacing the first part by $xyh$ and the second by $hy'x'$ | $1,2,3$ |

At a $U$ vertex simply concatenate the two routes. Each visited $T$ or petal appears once in $C$ and uses distinct low corners disjoint from all other blocks. A retained high-degree vertex $h$ occurs only when $C$ visits its anchor. The end of one segment and the start of the next count as one visit there. Other petals sharing $h$ use $xy$ if traversed by their two real ports. A suppressed high-degree vertex occurs only on its own double-petal edge. Thus the closed route repeats no vertex before returning to its start and the choices in different groups are independent.

A lifted digon still has length at least three. The virtual subgraph consists of stars centered at retained high-degree anchors and isolated double-petal edges, so it has no digon. A real edge parallel to an ordinary virtual edge would duplicate an original edge between the anchor and one of its petal's corners. For a real edge parallel to a double-petal edge the latter expands to at least two steps. Parallel real edges are distinct original edges. Two $U$ ends would violate simplicity, and passing through a $T$ or a petal with two real ports adds at least one step. Every lift is therefore a simple cycle of the original graph.

Let $a_C,p_C,s_C,d_C$ count the four rows in order. Each set of integer increments is an interval, so the routes realize every integer in the range

$$
t+a_C+p_C+d_C\ \le\ \ell\ \le\ t+2a_C+p_C+s_C+3d_C. \tag{4.1a}
$$

Here $a_C+p_C+s_C+2d_C\le t$ counts distinct $T$ vertices and petals on the cycle. In particular the upper endpoint is at most $3t$.

**Short base cycles use only direct real $UU$ edges.** If $t\le L$ and $a_C+s_C+d_C>0$, (4.1a) contains consecutive lengths, one giving an even cycle of length at most $3t$. In the remaining case with $p_C>0$ all petals use their direct edge. Fix a traversed petal $xy$. If its high vertex $h$ is unvisited, replace $xy$ by $xhy$ to obtain both parities. Otherwise follow the lifted cycle from $x$ to $h$ away from $y$. The first edge is external at $x$ and cannot be $xh$, so the arc has length at least two and its interior avoids $x,h,y$. Closing by $hx$ or by $hyx$ gives simple cycles of consecutive lengths. The even length is at most $3t+2\le4L+4$, a contradiction. Only direct real $UU$ edges remain on short base cycles. They have no parallel copies. Together with the digon analysis this proves that $F$ is simple.

Every base cycle of length at most $L$ is now an original odd cycle of length at least five. Two such cycles cannot share an edge. An ear of the second outside the first and the two arcs of the first would give three internally disjoint paths with the same ends. Two would have equal parity, giving an even cycle of length at most $2L$. Since high-degree vertices form an independent set, each such odd cycle has an edge with both ends originally cubic. Select one per cycle to form $R$ and put $r=|R|$. The selected edges have distinct ends since a cubic vertex cannot support two incident edge-disjoint cycles. The ordinary girth of $F-R$ exceeds $L$.

<a id="sec-4-2"></a>

### 4.2. Exact lengths on base edges

Give ordinary virtual edges length one and double-petal virtual edges length two. For the real edges form an auxiliary graph with one vertex per real port. Join the ports of each real edge and the two real ports of each petal. Petal ports have degree two and $T,U$ ports degree one. Each component is a path with ends at $T,U$ vertices or a cycle of petal ports. A path returning to the same base vertex still has distinct end ports. This partitions the real edges into chains. Assign shares to their ports, making the length of an edge one plus its two shares.

| Real chain | Assignment |
| --- | --- |
| Both ends at $T$, or a closed chain | Give each port $1/2$ |
| One $T$ and one $U$ end | Orient from $T$ to $U$, assigning one at each tail and zero at each head |
| Two $U$ ends | Give both ports of one edge zero. Orient each remaining edge towards the $U$ on its side and assign one at its tail and zero at its head |

The shares on a real edge sum to zero or one. Every $U$ share is zero, every $T$ share is $1/2$ or one, and the two real shares at a petal sum to one. This includes petals next to the selected edge of a $UU$ chain, with zero there and one on the outward edge. All lengths $\lambda(e)$ are therefore one or two. The number $W$ of length-one edges is the number of ordinary virtual edges plus the number of $UU$ chains. Each direct $UU$ edge is such a chain by itself, so $W\ge5r$.

Fix $C$ and put $q=\sum_{e\in C}(\lambda(e)-1)$. Regroup this sum by the four rows of the lifting table. A $T$ receives two real shares totaling between one and two. A petal traversed by both real ports receives one. A turn through an ordinary virtual edge receives a real share in $[0,1]$. A double-petal pair receives one from its virtual edge and two real shares, totaling between one and three. All $U$ shares vanish. Each contribution has been counted once, so

$$
a_C+p_C+d_C\le q\le 2a_C+p_C+s_C+3d_C,\qquad q\in\mathbb Z.
$$

Start with the least integer increment in each group. To add the remaining $q-a_C-p_C-d_C$ steps, use the smaller of the outstanding amount and the current capacity at each group. The capacities are $1,0,1,2$ respectively and their sum suffices. The lifting table realizes every intermediate integer. This constructs a cycle of length $t+q=\sum_{e\in C}\lambda(e)$, simple by §4.1. Half-integer shares are used only in the accounting.

<a id="sec-4-3"></a>

### 4.3. A strict spectral margin in three cases

Split the vertices of a graph $Q$ of minimum degree two as follows. For a vertex of degree $d\ge3$ make $d$ cubic copies, using consecutive triples of ports in cyclic order. For a bivalent vertex make three bivalent copies. Each end of every original edge is selected three times. Pair the occurrences at its ends by any bijection. The resulting graph maps to $Q$ injectively on each neighborhood. With $M$ edges and $b$ bivalent vertices in $Q$, the copy graph has $N=2M+b$ vertices, $a=2M-2b$ of them cubic.

**An entropy bound for a stationary transition law.** Let $I$ be a finite nonempty set, $B$ a zero-one matrix indexed by $I$, and $P$ a row-stochastic matrix with $P_{ij}>0$ only if $B_{ij}=1$. Take a probability row vector $\pi$ with $\pi P=\pi$. Sum only positive probabilities in the entropy. The mean conditional entropy per transition is

$$
h(P,\pi)=-\sum_{i:\pi_i>0}\pi_i\sum_{j:P_{ij}>0}P_{ij}\log_2 P_{ij}.
$$

Starting from $\pi$, a trajectory $\gamma=(i_0,\ldots,i_k)$ has probability $p_\gamma=\pi_{i_0}\prod_{u=0}^{k-1}P_{i_u i_{u+1}}$. The marginal at time $u$ is $\pi P^u=\pi$, so consecutive states have joint distribution $\pi_iP_{ij}$. Expanding the logarithm of the product and taking expectations gives

$$
-\sum_{\gamma:p_\gamma>0}p_\gamma\log_2 p_\gamma
=-\sum_{i:\pi_i>0}\pi_i\log_2\pi_i+k h(P,\pi).
$$

If there are $L_k$ positive-probability trajectories, concavity gives $\sum p_\gamma\log_2(1/p_\gamma)\le\log_2(\sum p_\gamma/p_\gamma)=\log_2 L_k$. Summing over intermediate states shows inductively that $(B^k)_{ij}$ counts all admissible $k$-step trajectories from $i$ to $j$. Hence

$$
2^{k h(P,\pi)}\le L_k\le \mathbf1^{\mathsf T}B^k\mathbf1\le |I|\,\|B^k\|_\infty,
$$

where the norm is the maximum absolute row sum. Fix $u>\rho(B)$. In complex Jordan form, the terms on the $j$th superdiagonal of a powered block are $\binom{k}{j}z^{k-j}$ with $j$ below the block size and $|z|<u$. For $z\ne0$ each term divided by $u^k$ is bounded. For zero eigenvalue high powers of that block vanish. Conjugating back by the fixed change of basis yields $\|B^k\|_\infty\le C_u u^k$. Taking $k$th roots, sending $k$ to infinity and then $u$ down to $\rho(B)$ gives

$$
2^{h(P,\pi)}\le\rho(B). \tag{4.3a}
$$

This allows reducible or periodic $B$ and zero entries in $\pi$.

Take $I$ to be the directed edges of $Z$ and $B_{(x,y),(v,w)}=1$ exactly when $y=v$ and $w\ne x$. From $(x,y)$ choose uniformly among the $\deg(y)-1$ successors. Each $(y,w)$ has $\deg(y)-1$ predecessors, each sending mass $1/(|I|(\deg(y)-1))$ under the uniform law, so that law is stationary. Each cubic vertex has three incoming directed edges contributing a bit of conditional entropy apiece. Bivalent vertices contribute zero. From $|I|=2|E(Z)|=2N+a$ and (4.3a),

$$
\log_2\rho(B)\ \ge\ \frac{3a}{2N+a}
=\frac12+\frac{5a-2N}{2(2N+a)}.
$$

1. **$W<m/8$.** Split the unsubdivided $F$, remove all $3W$ copies of the unit edges, then repeatedly peel vertices of degree at most one. The remaining $Z$ has $N\le2m$ and $a\ge2m-6W$. Peeling never decreases $2(|E|-|V|)$, which is $a$ in a graph with degrees two and three. Thus $5a-2N\ge6m-30W>2m$. The projection target is $F$ with all unit edges deleted and has ordinary girth greater than $L$. A simple cycle in the target lifts with **twice** its length.
2. **$W\ge m/8$ and $W-5r\ge m/100$.** Subdivide each length-two edge once, then remove $R$ to obtain $Q$ of ordinary girth greater than $L$. Here $M=2m-W-r$ and $b=m-W+2r$. Splitting gives $N=5m-3W$, $a=2m-6r$ and $5a-2N=6(W-5r)\ge0.06m$. A simple cycle in $Q$ has precisely the weighted length of its base cycle. The original graph realizes **the same length**.
3. **$W\ge m/8$ and $0\le W-5r<m/100$.** Now $r>m/50$. Use the same $Q$ as in case 2. After omitting its selected edge and the two adjacent edges, each short base cycle retains at least two direct unit edges between vertices of degree at least three. Other selected edges do not lower the degrees there. After splitting there are at least $6r$ such edges. Discard components of degree two throughout and suppress the remaining bivalent chains, recording their original lengths. There are $3a/2\le3m$ compressed edges, so a fraction $f>1/25$ have length one. The mean length is $\bar\ell\le(2N+a)/(3a)\le2$ by $5a-2N\ge0$.

**Strict improvement in case 3.** In components containing cubic vertices write $\ell_e$ for the length in $Z$ of the chain represented by a compressed edge $e$. Treat the ports of a compressed loop as distinct half-edges. For $0<\theta\le1/2$ put $x_e=1+\theta\mathbf1_{\{\ell_e=1\}}$. Give each direction of each original edge in the chain mass $x_e$. The total mass is $Q=2\sum_e\ell_e x_e$. Normalize by $Q$ to obtain the initial probabilities. At bivalent vertices continue along the chain. At cubic vertices denote the incident half-edge masses by $x_i,x_j,x_k$. The unnormalized flow entering on $i$ and leaving on $j\ne i$ and its transition probability are

$$
F_{ij}=(x_i+x_j-x_k)/2,\qquad P_{ij}=F_{ij}/x_i.
$$

The flow is positive because two masses are at least one and the third is at most $1+\theta$. Also $F_{ij}=F_{ji}$ and $F_{ij}+F_{ik}=x_i$. Thus the total inflow and outflow at each directed edge equal its mass, giving a stationary probability flow after normalization. Give components with all degrees two zero initial mass and the unique forward transition. Equation (4.3a) still applies.

On entry along $i$ the two probabilities are $1/2\pm u$, where $|u|=|x_j-x_k|/(2x_i)\le\theta/2$. Binary entropy $H(p)=-p\log_2p-(1-p)\log_2(1-p)$ has $H(1/2)=1$, $H'(1/2)=0$ and on $[1/4,3/4]$ satisfies

$$
H''(p)=-1/((\ln2)p(1-p))\ge-16/(3\ln2).
$$

Taylor's theorem gives $H(1/2+u)\ge1-8u^2/(3\ln2)\ge1-\theta^2$. For the last inequality use $\ln2>2/3$, for instance by integrating the tangent lower bound for the strictly convex function $1/x$ at the midpoint of $[1,2]$. Each chain has two directions arriving at branch vertices, each of mass $x_e$, even if the two ends coincide. The stationary probability of being at a branch is $2\sum_e x_e/Q=(1+\theta f)/(\bar\ell+\theta f)$. Substituting in (4.3a) and taking $\theta=1/200$ gives

$$
\log_2\rho(B)\ge
\frac{(1-\theta^2)(1+\theta f)}{\bar\ell+\theta f}
\ \ge\ \frac{(1-\theta^2)(1+\theta/25)}{2+\theta/25}
\ >\ \frac12+\frac1{40000}.
$$

For the middle inequality replace $\bar\ell$ by two in the denominator, after which the expression increases in $f$. Cases 1 and 2 give the same lower bound by $N\le5m$, $a\le2m$ and the counts above. We can therefore fix $\alpha=2^{1/2+1/40000}>\sqrt2$ independently of $n$ and of maximum degree. [Stationary flow and entropy](../notes/short-cycle-packing.zh.md)

<a id="sec-4-4"></a>

### 4.4. Preserving simplicity under projection

Splitting guarantees injectivity on neighborhoods only. Different copies may represent the same original vertex. We use the following spectral lemma. Suppose $Z$ has only degrees two and three, $N=|V(Z)|$ is sufficiently large, $\rho(B_Z)\ge\alpha>\sqrt2$, and $Z$ maps locally injectively to a graph $J$ of ordinary girth at least $C_0(\alpha)\log_2\log_2 N$. For some fixed $K=K(\alpha)$ each even $t$ in $[K\log_2 N,2K\log_2 N]$ is the length of a simple cycle whose vertices remain distinct in $J$.

**Counting closed walks.** Denote the locally injective homomorphism by $\varphi:Z\to J$. Put $\rho_*=2^{-1/2}$, $a_0=\alpha/2$, fix $\rho_*<s<a_0$, and choose $K$ with $s2^{1/K}<a_0$. For positive integers $j$ set $T_j=2^{-j}\operatorname{tr}(B_Z^j)$. Matrix multiplication shows that $2^j T_j$ counts rooted, oriented directed-edge sequences in which the last edge also makes a legal transition to the first. Let $D_t$ sum $|z/2|^t$ over the real eigenvalues of $B_Z$ with algebraic multiplicity. Perron–Frobenius supplies the real eigenvalue $\rho(B_Z)$, so $D_t\ge a_0^t$.

To bound the nonreal roots directly, take $B_Z f=z f$ with $f\ne0$ and set $y_u=\sum_{v\sim u} f_{uv}$. Eliminate $f_{vu}$ from $zf_{uv}=y_v-f_{vu}$ and the reverse equation to get $(z^2-1)f_{uv}=zy_v-y_u$. For nonreal $z$, $z^2\ne1$ implies $y\ne0$. Summing over $v\sim u$ gives, for the adjacency and diagonal degree matrices $A_Z,D_Z$,

$$
[z^2 I-z A_Z+(D_Z-I)]y=0.
$$

Normalize $y$ and multiply on the left by $y^*$. The two coefficients of the resulting monic quadratic are real by symmetry of the matrices. The other root is $\bar z$ and $|z|^2=y^*(D_Z-I)y\le2$. Triangularization expresses the trace of a power as the sum of the powers of the eigenvalues. For even $t$ the real terms are nonnegative, and there are at most $3N$ directed edges. Thus

$$
T_t\ge D_t-3N\rho_*^t. \tag{4.4a}
$$

**Completion and path polynomials.** Attach one new neighbor to each bivalent vertex and grow separate binary trees out to distance $t+1$ from the core. Join all leaves in a simple cycle to obtain a cubic graph $Y$. If there are no bivalent vertices take $Y=Z$. Since $t\ge4$, any nonempty leaf set is large enough. A nonbacktracking walk entering a tree from the core must move outwards until it reaches the leaf level. Thus such walks of length at most $t$ with both ends in the core stay there.

For the adjacency matrix $A$ of $Y$, let $P_j(A)_{xy}$ count walks of length $j$ from $x$ to $y$ with no internal backtracking, leaving the closing seam unchecked. The polynomials are

$$
P_0=1,\quad P_1=X,\quad P_2=X^2-3,\qquad P_j=XP_{j-1}-2P_{j-2}\quad(j\ge3).
$$

There are three immediate returns at each vertex for length two. For $j\ge3$, prepend one step to a walk of length $j-1$. In the illegal cases the first two steps are inverse. Removing them leaves a walk of length $j-2$ with two possible such prefixes, since the prefix must avoid the first edge of the remaining walk.

For a real eigenvalue $\lambda$ of $A$ let $z_1,z_2$ be the roots of $z^2-\lambda z+2=0$ in decreasing order of modulus. Set $a=|z_1|/2$, $b=\max(a,s)$. Since $|\lambda|\le3$, we have $\rho_*\le a\le1$. Write $Q_j=\sum_{l=0}^j z_1^{j-l}z_2^l$. The recurrence gives $P_j(\lambda)=Q_j-Q_{j-2}$ for $j\ge2$, including the double-root case. If $|\lambda|>2\sqrt2$, the roots are real with equal signs, so $|Q_j|\ge|z_1|^j$ and $|Q_{j-2}|\le|z_1|^{-2}|Q_j|\le|Q_j|/2$. Hence $|P_j|/2^j\ge a^j/2$, with $P_j>0$ for even $j$. The absolute bound for $j=1$ is immediate. If $|\lambda|\le2\sqrt2$ then $a=\rho_*$. For all eigenvalues and $j\ge1$ one also has

$$
|P_j(\lambda)|/2^j\le C_s b^j. \tag{4.4b}
$$

Choose $\rho_*<\sigma<s$. For $a\ge\sigma$ use $|z_2/z_1|\le(\rho_*/\sigma)^2<1$ and a geometric series for $Q_j$. For $a<\sigma$ use $|Q_j|/2^j\le(j+1)a^j\le b^j\sup_j(j+1)(\sigma/s)^j$. Apply the same bounds to $Q_{j-2}/2^j$ using $b\ge\rho_*$.

**Moments depending only on the core order.** Choose a real orthonormal eigenbasis $e_k$ of $A$ and associate $a_k,b_k$ to $\lambda_k$ as above. Set $w_k=\sum_{x\in V(Z)}|e_k(x)|^2$ and $S_j=\sum_k w_k b_k^j$. Completeness gives $\sum_k w_k=N$. Put $L_t=2^{-t}\sum_{x\in V(Z)}P_t(A)_{xx}$. In the outer band the even-power lower bound gives $b_k^t\le2P_t(\lambda_k)/2^t+s^t$. In the inner band $b_k=s$, and (4.4b) gives $b_k^t\le2P_t(\lambda_k)/2^t+(1+2C_s)s^t$. Summing with weights $w_k$ gives $S_t\le2L_t+O_s(Ns^t)$.

Peel inverse first and last edges from a walk in $L_t$ until the seam no longer backtracks. Peeling everything would contradict the absence of a reversal at the center. If $q\ge1$ steps were removed from each end, fix the remaining rooted directed walk. The first step of its restored tail must avoid both seam edges and has at most one choice. Each later step has at most two. This gives at most $2^q$ restorations with an extra factor $2^{-2q}$ in normalization, so $L_t\le\sum_{0\le q<t/2}2^{-q}T_{t-2q}$. An eigenvalue with $|z/2|\ge s$ must be real and contributes at most $|z/2|^t\sum_{q\ge0}(2s^2)^{-q}$. Other contributions are bounded in absolute value by $s^t$ times the same convergent series. It follows that

$$
S_t\le O_s(D_t+Ns^t). \tag{4.4c}
$$

**Local moments in one fiber.** Let $g$ be the girth of $J$. The core contains a cycle. Its projection is a nonempty internally nonbacktracking closed walk by local injectivity, so $g$ is finite. A shortest positive closed subsegment has distinct internal vertices, and simplicity and nonbacktracking rule out lengths one and two. If a projected walk repeats a vertex before its final return, cutting at those two cyclic positions produces two parts each of length at least $g$. Thus (4.4a) suffices for $t<2g$. For $t\ge2g$ put $r=\lfloor(g-1)/2\rfloor$, $h=2r$.

Let $F_v$ project orthogonally in the coordinate space of $Y$ onto $\varphi^{-1}(v)\subset V(Z)$. Two distinct nonbacktracking walks of length $r$ starting in this fiber cannot end at the same vertex of $Y$. Otherwise concatenate one with the reverse of the other and cancel their common tail. Full cancellation would mean identical walks because they have the same length. Otherwise a core-to-core internally nonbacktracking walk of length between 1 and $h$ remains, entirely in the core. Its ends project to $v$ and local injectivity preserves internal nonbacktracking. This would give a cycle of length at most $h<g$ in $J$.

By symmetry of $P_r(A)$ the entry of $P_r(A)^2$ at two vertices $x,y$ in a fiber counts pairs of walks from them to a common endpoint. Off-diagonal entries vanish and the diagonal entries count all $3\cdot2^{r-1}$ walks from $x$. Define $b(A)e_k=b_k e_k$. For each eigenvalue, $b_k^h\le s^h+\rho_*^h+4(P_r(\lambda_k)/2^r)^2$ by the inner-band value $a_k=\rho_*$ and the outer-band absolute lower bound. Compressing to the fiber and using $\rho_*^h=2^{-r}\le s^h$ gives the quadratic-form bound

$$
F_v b(A)^h F_v\preceq (s^h+\rho_*^h+6\cdot 2^{-r})F_v\preceq 8s^h F_v. \tag{4.4d}
$$

**Subtracting all repeated projections.** Fix two cyclic times with spacings $i,j=t-i$. Rotate the starting point to the first time, a bijection of labeled walks. For each fiber take the core vertices $x,y$ at the cuts. Relaxing the two seams gives the upper bound $\sum_v\sum_{x,y\in\varphi^{-1}(v)}P_i(A)_{xy}P_j(A)_{yx}$. Write it as a trace, divide by $2^t$ and expand in the eigenbasis to get

$$
\sum_{k,l} H_{kl}\,\frac{P_i(\lambda_k)}{2^i}\frac{P_j(\lambda_l)}{2^j},
\qquad H_{kl}=\sum_v|\langle e_k,F_v e_l\rangle|^2.
$$

The matrix $H$ is symmetric and nonnegative. By (4.4d),
$\sum_l H_{kl} b_l^h=\sum_v\langle F_v e_k,b(A)^h F_v e_k\rangle\le8s^h w_k$.
The weight $w_k$ occurs because $\sum_v F_v$ covers only the core coordinates.

A collision requires $i,j\ge g>h$. For $x,y>0$ one has $(x^{i-h}-y^{i-h})(x^{j-h}-y^{j-h})\ge0$. Multiply by $x^h y^h$, put $x=b_k,y=b_l$, sum against $H_{kl}$ and use symmetry to obtain $\sum H_{kl} b_k^i b_l^j\le\sum H_{kl}b_k^{t-h}b_l^h\le8s^h S_{t-h}$. There are at most $t^2$ pairs of times. By (4.4b) and weighted Hölder the normalized number of bad walks is at most

$$
8C_s^2t^2s^h S_{t-h}\le 8C_s^2t^2s^h N^{h/t} S_t^{1-h/t}.
$$

Here write $w_k b_k^{t-h}=w_k^{h/t}(w_k b_k^t)^{1-h/t}$ and use $\sum_k w_k=N$. Write $U_t$ for the number of rooted closed walks with repeated projections divided by $2^t$ and put $\beta=s\,2^{1/K}/a_0<1$. Since $t\ge K\log_2 N$ and $D_t\ge a_0^t$, we have $Ns^t/D_t\le\beta^t\le1$. Choose $M_s\ge1$ in (4.4c) depending only on $s$ so that $S_t\le M_s(D_t+Ns^t)\le2M_sD_t$. The two bounds take the form

$$
\frac{T_t}{D_t}\ge 1-3\beta^t,\qquad
\frac{U_t}{D_t}\le 8C_s^2(2M_s)t^2 s^h (N/D_t)^{h/t}
\le 16C_s^2 M_s\, t^2\beta^h. \tag{4.4e}
$$

The first follows from (4.4a) and $\rho_*<s$. The second applies for $t\ge2g$, while $U_t=0$ for $t<2g$. When $1-3\beta^t>1/2$ and the upper bound for bad walks is below $1/2$, $2^t(T_t-U_t)$ is a positive integer. Take a walk it counts, with core vertices $x_0,\ldots,x_{t-1},x_t=x_0$. The map $u\mapsto\varphi(x_u)$ is injective for $0\le u<t$, consecutive images are adjacent and the last is adjacent to the first. This witnesses a simple $t$-cycle in $J$. For general $\alpha$, take $C_0>2/\log_2(1/\beta)$ in the bound $g\ge C_0\log_2\log_2 N$. As $h\ge g-2$ and $t\le2K\log_2 N$, we have $t^2\beta^h\le4K^2\beta^{-2}(\log_2 N)^{2-C_0\log_2(1/\beta)}\to0$ uniformly throughout the interval.

**Constants and conclusion.** Take $s=2^{-1/2+1/160000}$, $K=160000$, $\alpha=2^{1/2+1/40000}$ from §4.3 and $a_0=\alpha/2$. Then $N(s/a_0)^t\le N^{-2}$ and $s\,2^{1/K}/a_0=2^{-1/80000}$. For $g\ge200000\log_2\log_2 N$ the bound $h\ge g-2$ makes the bad-walk ratio $O_s((\log_2 N)^{-1/2})$, eventually strictly smaller than the total divided by $D_t$.

In case 1, $a\ge2m-6W>5m/4$. In the other cases $5r\le W\le m$ gives $a=2m-6r\ge4m/5$. Thus $2n/5\le4m/5\le a\le N\le5m\le15n$, so taking $n$ sufficiently large suffices uniformly. Put $L=\lceil200000\log_2\log_2(15n)\rceil$. Eventually $4L+4\le10^6\log_2\log_2 n$, so **$C=10^6$** works. Take the least power of two $t$ at least $K\log_2 N$. It lies in the interval of the spectral lemma. In case 1 the resulting cycle in $J$ uses only length-two edges, lifting to length $2t$ by §4.2. In the other cases every visited subdivision vertex is bivalent, so both of its edges are used. Suppressing these vertices preserves distinctness of the remaining base vertices, and the base is simple. The resulting simple base cycle has weight $t$ and lifts with length $t$. Both lengths are powers of two. This proves the theorem. The [full proof](../theorem-4.en.md) gives explicit polynomial and collision constants allowing $n_0=2^{2^{400}}$, with no attempt at optimization. The [Lean proof](../../lean/Erdos64/TheoremFour.lean) covers the conclusion in the original graph and uses only `propext`, `Classical.choice` and `Quot.sound`.

<a id="sec-4-5"></a>

### 4.5. A fixed ordinary-girth threshold

**Theorem.** There is an absolute integer $g_*$ such that every nonempty finite simple graph of minimum degree at least three and ordinary girth at least $g_*$ has a power cycle. Moreover there are absolute $c>0,L_*$ such that every $n$-vertex counterexample contains at least $cn$ vertex-disjoint simple cycles of length at most $L_*$. If all odd cycles pass through one vertex, at most one packed cycle is odd. The constants are independent of maximum degree. The proof gives no $g_*$ suited to a numerical search.

First prove fixed-girth thresholds in two bounded-degree settings. One has maximum degree three and average degree at least $2.99$. The other has a fixed upper degree bound and average degree at least $3+\eta$ for fixed $0<\eta\le0.01$. A local spectral count finds a short cycle outside a prescribed region, and density ensures enough positions from which it can be extended. Choose two nearly opposite positions so that the arcs differ by one, two or four steps. Join eight chains of these pieces, using the residues modulo four of actual paths through the central tree and four-step adjustments in the pieces to realize a particular power of two. For general degrees, depending on total degree excess over three, either trim excess edges or delete a small number of high-degree vertices. Large ordinary girth gives a separate bound on the degree lost in the latter operation. Applying the argument to a set meeting all short cycles gives the packing conclusion. [Average degree, the eight chains and packing](../notes/fixed-ordinary-girth-general.zh.md) · [Incidences at high-degree vertices](../notes/high-degree-incidences-and-short-cycles.zh.md)

**Length and packing at a common length.** With a larger absolute girth threshold the power cycle in an $n$-vertex graph of minimum degree three can be chosen to have length $O((\log(2n)(1+\log\log(2n)))^2)$. Within this bound some power $P$ occurs on $\Omega(n/(\log(2n)(1+\log\log(2n)))^2)$ edge-disjoint cycles, even for unbounded maximum degree. Without the girth assumption, failure of the conclusion forces linearly many vertex-disjoint cycles of a common bounded length. The proof changes the density threshold to shorten connecting paths and checks the length budgets at high-degree vertices and in the endpoint graph after edge deletions. This quantitative strengthening is a written result. [Quantitative proof](../notes/eg64-fixed-girth-short-power-packing.zh.md)

<a id="sec-4-6"></a>

### 4.6. Linear packings of short even cycles and small thetas without a degree cap

**Theorem.** For some fixed integer $M$ and constant $c>0$ every $n$-vertex counterexample contains at least $cn$ vertex-disjoint thetas of at most $M$ edges each. A theta is the union of three distinct internally vertex-disjoint simple paths between the same two distinct vertices. Two paths have lengths of the same parity, so each theta contains an even cycle of length at most $M$. Thus minimum degree at least three and even girth greater than $M$ suffice for a power cycle. No conditions on odd cycles, maximum degree or order are needed.

For bounded maximum degree, handle short odd and even cycles in the path construction of §4.5. Absence of small thetas rules out short external ears. To remove the degree bound one needs to show that if a small vertex set carries a fixed proportion of the incidences, there is a small theta outside it. Under the contrary assumption a sequence of finite graphs, split so as to preserve short paths, converges to a cactus. A positive fraction of bivalent vertices are marked and distinct marks have no path of length $2^k-2$ between them. If a stationary nonbacktracking path on a spanning tree of the cactus encounters both marks and adjustable cycle segments, segments of the same type recur at positive density. Take a section between marks and change arcs independently in different cycles to realize a forbidden length exactly. Branch counts on trees exclude acyclic components. Finally apply the incidence estimate to a set hitting all small thetas to obtain a linear packing lower bound. [Two-ended extension at bounded degree](../notes/fixed-even-girth-average.zh.md) · [Limits, arc replacements and finite graphs](../notes/fixed-theta-general.zh.md)

**Quantitative strengthening without small thetas.** Put $F(n)=(\log(2n)(1+\log\log(2n)))^2$. For minimum degree at least three, excluding thetas of at most an absolute $M$ edges gives $\Omega(n/F(n))$ edge-disjoint cycles of a single power length $P=O(F(n))$. This includes graphs of small ordinary girth with even girth above $M$. For every $0<\alpha<1$, increasing the fixed threshold gives at least $\Omega_\alpha(n^{1-\alpha})$ **vertex-disjoint** cycles of a common power length, without bounding maximum degree. Conversely, for each fixed integer $r\ge2$ there are connected bipartite graphs of minimum degree three and girth above $2r$ in which every family of vertex-disjoint cycles, even of unrestricted lengths, has size $O_r(n^{1-1/r})$. These are written results. [Short common lengths, packing and the bipartite construction](../notes/eg64-fixed-girth-short-power-packing.zh.md)

<a id="sec-4-7"></a>

### 4.7. Two exits from short cycles and bounded-degree subdivisions of $K_4$

The conclusion of §4.6 can retain two external edges at each short cycle. Every counterexample has at least $c'n$ vertex-disjoint subgraphs consisting of a simple cycle of length at most $M$ and edges $xu,vy$. The vertices $u,v$ are distinct on the cycle, $x,y$ are distinct off it, and the two routes from $x$ to $y$ along the arcs differ by exactly one or two in length. Disjointness includes $x,y$. Delete a small number of high-degree vertices and mark the relevant remaining bivalent vertices so that no two marks have a common neighbor. Shorten locally near short cycles avoiding exceptional vertices until distinct cycle vertices have no common external neighbor. Choose nearly antipodal vertices of degree at least three on the cycle to obtain the two edges simultaneously. [Packing exits and counting around the cycle](../notes/short-theta-exits.zh.md)

With a maximum degree bound $b$, some $c_b,N_b>0$ ensure that every counterexample has at least $c_bn$ vertex-disjoint subdivisions of $K_4$ on at most $N_b$ vertices each. Each has four branch vertices linked in all six pairs by paths with disjoint interiors. The key deficit bound is $|V(J)|\le2500\sum_v(3-d_J(v))_+$ for every nonempty finite simple graph $J$ with no 4-cycle and no $K_4$ minor. In the tree of triangle bags of a partial 2-tree the deficit bounds the number of branching and leaf bags. The intermediate chains are outerplanar and can be counted along their bounded faces. The local bounded-degree deficit theorem then supplies a bounded subdivision even after deletion of a small proportion of vertices. [Outerplanar counts, decomposition and packing](../notes/local-k4-subdivision.zh.md)

Both results are written proofs. They give local path choices and their abundance. To infer the conjecture one would still need to control which choices occur on a single simple cycle and the lengths of the paths that join them.

In a 3-connected graph of bounded maximum degree take $m$ disjoint bounded-length cycles, each with vertices outside it. After contracting them there is a simple base cycle of some length $h$ whose expansion permits independent length-changing switches at at least $c(m/n)h$ positions. Here $n$ is the original order and $c$ depends only on the degree and length bounds. Sample uniformly from the binary cycle space and decompose into simple cycles. This estimate gives no growing lower bound for $h$. Under 2-connectivity, even cubic bipartite graphs with linearly many hexagons equipped with external paths may have every simple cycle meet at most two designated pieces. [Port choice and a 2-connected construction](../notes/prescribed-turn-packing.zh.md)

If the original graph is also a counterexample, all the given cycles are induced and $m\ge\eta n$, one may retain linearly many and supply each with a bounded simple external ear. Its ends cut the cycle into unequal arcs, and the cycles together with their ears are still vertex-disjoint. For triangles, pentagons and hexagons the differences can be taken to be one, one and two respectively. [Packing ears on prescribed short cycles](../notes/short-ears-for-packed-cycles.zh.md)

In 3-connected cubic graphs even a large count of primitive closed walks cannot certify a simple cycle of the same length. For each fixed window $r$ and $0<a<b$ there are examples with no simple cycle in $[a\log n,b\log n]$ but at least $cn(3/2)^P$ rooted oriented primitive closed walks for every sufficiently large power of two $P$ in this interval. Every $r$ consecutive steps of each such walk have distinct vertices. The graphs have simple power cycles on another scale. [Construction and counts](../notes/locally-simple-primitive-walks.zh.md)

<a id="sec-4-8"></a>

### 4.8. One deletion, 4- and 8-cycles, and transversals of $K_4$ subdivisions

**One-deletion theorem.** If $\delta(G)\ge3$ and deleting some vertex $x$ leaves a graph with no $K_4$ minor, equivalently $\operatorname{tw}(G-x)\le2$, then $G$ contains a 4- or an 8-cycle. A cubic graph on ten vertices shows that eight is necessary. Attach a triangle externally to each of three alternating edges of a hexagon, then add one vertex adjacent to the three new corners. There is no 4-cycle, and detouring through two of the triangles gives an 8-cycle. For a direct proof of the upper bound take the ends of a real edge in a leaf block of $G-x$ as roots. Decompose the network between them into series and parallel compositions. Every internal bivalent vertex must be adjacent to $x$, so two such vertices cannot be connected by a simple path of length two or six. Together with the excluded cycles this leaves fifteen oriented networks. The only possible nontrivial block with a direct root edge is a triangle. A triangular leaf block has two vertices of degree two in $G-x$ and closing through $x$ gives a 4-cycle. [The fifteen networks](../notes/apex-partial-two-tree.en.md) · [Short proof for an outerplanar remainder](../notes/apex-outerplane-eight.en.md)

An independent enumeration of actual graphs gives the same bound. Keep $x$ in every bag, increasing the boundary and bag sizes in a width-two decomposition to three and four respectively. Permuting only ordinary labels and forgetting only ordinary vertices still covers all such graphs. Boundaries of size three and four give 14 and 76 labeled states, forming 28 classes in total under the permitted isomorphisms. Of 1,349 candidate partial graphs checked, none produced an accepting final state in the closure. This recurrence covers arbitrary orders, with at most sixteen vertices in an individual candidate. [Verifier with the option `--fixed-apex`](../../computations/verify-treewidth-direct.mjs)

**Two deletions.** If deleting two vertices leaves **pathwidth** at most two, the same 4- or 8-cycle bound holds. Two independent recurrences each exhaust 451 states. With **treewidth** at most two after deletion the bound fails. A 26-vertex cubic graph of Markström has treewidth at most two after two deletions, no 4- or 8-cycle, and 165 cycles of length sixteen. Whether sixteen always suffices in the two-deletion treewidth case is left open here. [Recurrences, elimination order and spectrum](../notes/two-deletions-pathwidth-two.zh.md)

**Transversal theorem with unrestricted maximum degree.** There is an absolute $c>0$ such that in every $n$-vertex counterexample, any set $X$ whose deletion leaves treewidth at most two satisfies $|X|\ge cn$. Equivalently, a set meeting every subdivision of $K_4$ must have linear size. For the equivalence use cubicity of $K_4$. In each branch set of its minor model join the three contacts by a tree and take the three paths from their median to the contacts to obtain a subdivision.

The following stability inequality uses a finite check. Let $Q$ be a partial 2-tree with a marked set $M$. If it avoids cycles of lengths $4,8,16,32$ and simple paths of lengths $2,6,14,30$ between distinct marks, then

$$
|V(Q)|\le C|\{v:d_Q(v)+\mathbf1_{v\in M}<3\}|,\qquad C=6100.
$$

Join all marks to one auxiliary vertex to turn the four excluded path lengths into the four cycle lengths. In a decomposition of the partial 2-tree choose one bag per vertex below the required degree. In the minimal subtree connecting the chosen bags, chains between branches without a chosen bag have at most 26 bags. Full enumeration gives four states at level 26 and none at level 27. Branches outside the subtree attach through pairs of vertices, with at most 15 internal vertices per pair. Counting bag by bag gives the inequality. [Stability and levels](../notes/marked-partial-two-tree-stability.zh.md) · [Unpruned verifier](../../computations/marked_strip_stability.py)

Let $A$ denote the absolute average-degree threshold from the Liu–Montgomery theorem above which a finite simple graph has a power cycle. Set $h=2C$, $S_0=X$. Given $S_i$, for each $t=2,4,8,16,32$ choose a maximal family of simple $t$-edge paths with distinct ends in $S_i$ and interiors outside $S_i$, pairwise internally disjoint within the family. A repeated endpoint pair gives a $2t$-cycle. The simple graph using the paths as edges also avoids power cycles, since every simple cycle expands to a simple cycle of exactly $t$ times its length. Thus each family has size at most $A|S_i|/2$. Add all internal vertices from the five families to $S_i$ to obtain $S_{i+1}$. Then $|S_h|\le L^h|X|$ with $L=1+57A/2$. [Liu–Montgomery, Theorem 1.1](https://arxiv.org/pdf/2010.15802#page=3)

The closed neighborhoods are nested, so some $i<h$ satisfies $|N[S_{i+1}]\setminus N[S_i]|\le n/h$. Put $S=S_{i+1}$, $Q=G-S$, and mark the bivalent vertices of $Q$ adjacent to $S_i$ in $G$. Since $S$ contains $X$, $Q$ is a partial 2-tree. A simple path of length $t-2$ between distinct marks for $t=4,8,16,32$ could be extended by one edge at each end into $S_i$, giving a $t$-cycle or an addition to the corresponding maximal family. Unmarked bivalent vertices lie in the neighborhood difference above. Each vertex of degree at most one in $Q$ has two distinct neighbors in $S$ and can serve as the midpoint of a two-edge path. The endpoint graph argument bounds their number by $A|S|/2$. Thus stability yields

$$
n-|S|\le C\bigl(n/h+A|S|/2\bigr),\qquad
 n\le (2+CA)L^h |X|.
$$

This proves the transversal theorem. The Erdős–Pósa bound of Cames van Batenburg, Huynh, Joret and Raymond for fixed planar minors is $O(k\log(k+1))$. Applying it with $K_4$ yields $\Omega(n/\log(2n))$ disjoint subdivisions in any counterexample. At least half have order at most twice the mean, so one may simultaneously require order $O(\log(2n))$ each. Within a fixed proper minor-closed class, the linear transversal and packing bound gives $\Omega(n)$ subdivisions of bounded order even without bounding maximum degree. [Planar minor packing, Theorems 1.1 and 2.6](https://arxiv.org/pdf/1807.04969)

One may bound the actual length found. Set $D=(64+CA)L^h$. For nonempty $X$, if $G-X$ has treewidth at most two and $n>D|X|$, then $G$ has a power cycle of length at most $D|X|$. Suppose only powers up to that bound are excluded. Inductively, in round $i$ each endpoint graph has at most $L^i|X|$ vertices. A power cycle in it expands to length at most $32L^i|X|$, and a repeated endpoint pair gives length at most 64. The same average-degree threshold applies at every round. In the final estimate of low-degree vertices using $S$, the expansion factor is only two. The previous inequality gives $n\le(2+CA)L^h|X|$, a contradiction.

**An explicit bound using the first five forbidden lengths.** Keep $h=12200$. Excluding just $4,8,16,32,64$ still prevents repeated endpoint pairs within each family, so each has at most $\binom{|S_i|}{2}$ paths. For nonempty $X$, $|S_{i+1}|\le30|S_i|^2$, hence $|S_h|\le(30|X|)^{2^h}$. The forbidden paths between bivalent marks are unchanged. There are at most $\binom{|S|}{2}$ vertices of degree at most one, so

$$
n\le 2|S|+2C\binom{|S|}{2}\le(C+2)(30|X|)^{2^{h+1}}.
$$

The case $X=\varnothing$ is impossible since every nonempty partial 2-tree has a vertex of degree at most two. For each fixed deletion budget $k$ the existence of a counterexample in this class reduces to a finite decision problem. The displayed bound is computable but extremely large. No enumeration for all $k$ is claimed. In a general counterexample the six paths joining the four branch vertices can still have differing lengths, and a power cycle does not yet follow.
