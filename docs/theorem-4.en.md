# Theorem 4. Power-of-two cycles forced by even girth

[中文版](theorem-4.zh.md) · [Stage results](results.en.md)

**Theorem.** Set $C=10^6$ and $n_0=2^{\,2^{400}}$. For every integer $n\ge n_0$ and every finite simple graph $G$ on $n$ vertices, suppose that every vertex has degree at least three and $G$ has no simple even cycle of length at most $C\log_2\log_2 n$. Then there is an integer $k\ge2$ such that $G$ contains a simple cycle of length exactly $2^k$. The graph may be disconnected. The degrees of its high-degree vertices and its number of triangles are unrestricted. The constants make the order threshold explicit.

**Cycle witnesses.** In a simple graph $X$, a simple cycle of length $q\ge3$ can be given by an injection $x:\mathbb Z/q\to V(X)$ such that $x_i$ and $x_{i+1}$ are adjacent, with cyclic indices. Following its edges yields the closed walk $x_0,\ldots,x_{q-1},x_0$. Its vertex list has no repetition after the first entry is dropped. Its undirected edges are distinct as well. Equal oriented edges have equal starting indices, and equality after reversal would imply $2=0\bmod q$. This is therefore a nonempty closed trail satisfying $\mathrm{IsCycle}$, of length exactly $q$. Conversely, the first $q$ vertices of such a trail give the injection. We use this representation for concatenation and projection. An acyclic graph has infinite ordinary girth. In the intermediate base multigraph we also allow a cycle of length two formed by two distinct parallel edges.

**Structure of the proof.** First fix an integer $L\ge5$ and assume $G$ has no simple even cycle of length at most $4L+4$. Part 1 constructs finite simple graphs $Z,J$, a homomorphism $\phi:Z\to J$ injective on each neighborhood, and a multiplier $c\in\{1,2\}$ with the following properties.

- The degrees of the core $Z$ belong to $\{2,3\}$, its order $N$ satisfies $2n/5\le N\le15n$, and the target $J$ has ordinary girth greater than $L$.
- The degree counts in the core or its proportion of chains of length one imply the bound $\rho(B_Z)\ge 2^{1/2+1/40000}$ for its directed-edge matrix in Part 2.
- Every simple cycle of length $t$ in $J$ gives a simple cycle of length $ct$ in $G$. The case of the construction fixes the multiplier before a cycle is chosen.

From the spectral lower bound and the girth condition, Part 3 counts, for each even $t$ in a specified interval, at least one closed walk projecting to a simple cycle in $J$. Part 4 checks the constants and lifts a vertex sequence to $G$. We use the spectral theorem for finite real symmetric matrices, the complex Jordan decomposition, and the inequalities of Jensen and Hölder. The counts, transition distributions and eigenvalue bounds are derived below.

## 1. The core, the target and cycle lifting

### 1.1. The original graph and the contracted graph

Among spanning subgraphs of minimum degree at least three choose one, $G_0$, with the fewest edges. The finite set of candidates contains $G$. Each cycle of $G_0$ uses the original edges and has the same length in $G$, so the forbidden even lengths are inherited. An edge whose endpoints both had degree at least four could be deleted. Thus each edge has an endpoint of degree three. Call vertices of degree three low and the others high. The high vertices are independent. Charging each edge to one low endpoint gives $|E(G_0)|\le3n$. Two distinct triangles sharing an edge would give a simple four-cycle on their other four edges. Hence the triangles are edge-disjoint, and a low vertex cannot lie on two of them, which would require four incident edges. Every triangle has either three low vertices or exactly one high vertex.

Contract each all-low triangle to a vertex of type $T$. For every other triangle $hxy$ replace its two low vertices $x,y$ by a petal vertex and join it to $h$ by a virtual edge. Discard all original triangle edges. Keep the other original edges as real edges, recording their original endpoint vertices as ports. Distinct ports of a $T$ vertex correspond to distinct low corners. A petal has two real ports from $x,y$ and one virtual port. A high vertex of original degree $d$ in $s$ triangles now has degree $d-s$ with $2s\le d$. Since $d\ge4$, its degree can be below three only if $d=4,s=2$. In this case suppress the vertex and its two virtual edges and add a virtual edge between its two distinct petals. Call this a double-petal edge and the other virtual edges ordinary. The surviving original vertices are anchors of type $U$. Write $F$ for the resulting graph, temporarily allowing parallel edges, and count $m=|E(F)|$ with multiplicity.

No real edge is a loop. If both its endpoints belonged to one nontrivial contracted block, it would have been a second edge between two low vertices of the same triangle, contradicting simplicity. The endpoints of every virtual edge are distinct by construction. Let $T_0,P_0,U_0,D_0$ count, respectively, the vertices of type $T$, the petals, the surviving anchors and the suppressed high vertices. Counting original vertices and edges gives

$$
|V(F)|=T_0+P_0+U_0,\quad n=3T_0+2P_0+U_0+D_0,\quad
m=|E(G_0)|-3T_0-2P_0-D_0.
$$

Each suppressed high vertex has two petals of its own. Thus $2D_0\le P_0$ and $n\le3|V(F)|$. Every base vertex has degree at least three, so the degree sum gives
$$ n/2\le m\le3n. \tag{G1} $$

### 1.2. Lifting a simple base cycle

In $F$ take a simple base cycle $C$ of $t$ edges, allowing a digon of distinct parallel edges. Keep all of its real edges. The table connects their ports, grouping an ordinary virtual edge with its petal and a double-petal edge with both its petals. The last column gives the number of edges to add to the base length $t$.

| Passage on the base cycle | Route in the original graph | Increment |
|---|---|---|
| Two distinct real ports of $T$ | Join their low corners directly or via the third corner | $1,2$ |
| Both real ports of a petal | Take $xy$, avoiding the high corner $h$ | $1$ |
| A real petal port and an ordinary virtual edge | From the actual low corner $x$ take $xh$ or $xyh$ | $0,1$ |
| Double-petal edge | From low corner $x$ pass through the suppressed high vertex $h$ to low corner $z$ on the other side. Either side can also use the other low corner of its petal | $1,2,3$ |

At an anchor $U$ the end of one segment and the start of the next count as a single visit. Each low corner belongs to just one block, and each base vertex is visited only once. Hence no low corner is repeated. A surviving high vertex appears only if the base cycle visits its anchor. Other petals of the same anchor traversed between real ports use $xy$ and avoid $h$. A suppressed high vertex occurs only if its particular double-petal edge is used. The route choices can thus be made independently.

The virtual edges form stars and isolated double-petal edges, so the base cycle has a real edge. If $t=2$, a real edge cannot parallel an ordinary virtual edge. The high anchor $h$ already uses both original triangle edges to the two low corners, and has no second edge to either one. If a real edge parallels a double-petal edge, expanding the latter takes at least two steps. Parallel real edges cannot both join two anchors, since they are distinct original edges. At least one end then takes an internal step in a block of type $T$ or in a petal. Every lift therefore has at least three edges and is a simple cycle.

Write $A,P,S,D$ for the numbers of occurrences of the four rows of the table. Then $A+P+S+2D\le t$. The local choices are full integer intervals, so every integer in the following length interval is realized.
$$ t+A+P+D\ \le\ell\le\ t+2A+P+S+3D\ \le3t. \tag{G2} $$
Indeed, start at the lower bounds and in each group add the smaller of its remaining capacity and the increment still required.

Suppose now $t\le L$. If $A+S+D>0$, (G2) contains consecutive integers, giving a simple even cycle of length at most $3L$. Otherwise, if any petal uses both real ports, fix one and use the direct edge in every such petal. If its high corner $h$ is off the resulting cycle, replace $xy$ by $xhy$, increasing the length by one. If $h$ is on the cycle, go from $x$ in the direction away from $y$ until reaching $h$. The interior of this arc avoids $x,h,y$. Its first edge is the external edge of $x$, distinct from $xh$, so the arc has length at least two. Close it by $hx$ or $hyx$ to obtain simple cycles of consecutive lengths. In either event we get a forbidden simple even cycle of length at most $3t+2\le4L+4$.

Consequently every base cycle of length at most $L$ uses only direct real $UU$ edges, all present in the original graph. Its simplicity excludes base digons, so $F$ is simple from now on. These short cycles have odd length and length at least five. All triangles of $G_0$ have already been treated, leaving no triangle of three $U$ vertices.

If distinct short cycles share an edge, follow the second cycle along an ear that leaves the first and next returns to it. The ear has distinct endpoints since the second cycle is simple and the cycles share an edge. Its interior avoids the first cycle and it uses at least one edge outside the first, possibly a single chord. Together with the two arcs of the first cycle, the ear gives three internally vertex-disjoint paths with the same ends. Two have lengths of the same parity and form a simple even cycle of length at most $2L$, a contradiction. Thus the short cycles are edge-disjoint. Each one contains an edge between original low vertices, since otherwise independence of the high vertices would force strict alternation around an odd cycle. Choose one such direct $UU$ edge per cycle to form $R$ and put $r=|R|$. A degree-three vertex cannot be shared by two edge-disjoint cycles. The $2r$ chosen endpoints are thus distinct, occur on no other short cycle, and retain degree three in $F$ because they are low vertices outside the triangles. The ordinary girth of $F-R$ exceeds $L$.

### 1.3. Weights realized exactly in the original graph

Give ordinary virtual edges weight one and double-petal edges weight two. To assign real-edge weights, make an auxiliary graph whose vertices are the real ports. Link the ends of each real edge, and link the two real ports of each petal. All degrees are one or two. The path endpoints are the ports at $T,U$. Cycle components consist entirely of petal ports. Each real port belongs to just one component. Even if a path ends at ports of the same base vertex, they are distinct endpoints of this path.

- On paths with both ends at $T$ and on cycle components, give each port a share of $1/2$.
- Orient a path from $T$ to $U$. Give the initial port of each real edge one and its final port zero.
- On a path between vertices of type $U$, choose one real edge and assign zero at both ends. Orient the remaining real edges toward their respective end of type $U$, giving one at the initial port and zero at the final port.

Give each real edge weight one plus its two shares. Its weight $\lambda$ is always one or two. A port at $U$ receives zero, a port at $T$ receives one half or one, and the two real ports of a petal receive one in total. Call weight-one edges light. Their number $W$ is the number of ordinary virtual edges plus the number of $UU$ path components. Each direct $UU$ edge forms its own component, so all edges on short base cycles are light. Those cycles are edge-disjoint and each has at least five edges, giving $5r\le W\le m$. In particular, every edge in $R$ is light.

For a fixed base cycle group $q=\sum_{e\in C}(\lambda(e)-1)$ according to (G2). A visit to $T$ contributes an amount in $[1,2]$, a real-to-real petal contributes one, an ordinary virtual turn lies in $[0,1]$, and a double-petal turn contributes an amount in $[1,3]$, including the extra unit on its virtual edge. This counts the share of each used port once. The sum $q$ is integral, and $t+q$ lies in (G2). Independent routing and the integer allocation therefore give a simple cycle in $G_0$ of length exactly $\sum_{e\in C}\lambda(e)$.

### 1.4. Splitting vertices and the three cases

Given a simple graph $Q$ of minimum degree at least two, write $M=|E(Q)|$ and let $b$ count its degree-two vertices. At a vertex $v$ of degree $d\ge3$, cyclically order the $d$ ports, make $d$ copies, and let copy $i$ select ports $i,i+1,i+2\pmod d$. For a degree-two vertex make three copies, each selecting both ports. At each end of an original edge exactly three copies select it. Join the two triples by any bijection. Even when $d=3$ there are three distinct copies.

Each copy in the resulting $Z_0$ has degree equal to its number of selected ports. Since $Q$ has no loops, neither does the split graph. There are no parallel edges because distinct ports in $Q$ lead to distinct neighbors, and a fixed copy takes part in only one pairing per original edge. The map $\phi(v_i)=v$ preserves adjacency and sends the neighbors of each $v_i$ to distinct vertices. Write $N_0=|V(Z_0)|$ and let $a_{\rm split}$ count the degree-three copies. The degree sum gives
$$ a_{\rm split}=\sum_{d(v)\ge3}d(v)=2M-2b,\qquad N_0=a_{\rm split}+3b=2M+b. \tag{G3} $$
Restricting the map after deleting edges or vertices preserves its injectivity on neighborhoods. Each nonbacktracking step projects to a nonbacktracking step. If the target has girth $>L$, the source has no simple cycle of length at most $L$, since its cyclically nonbacktracking image would contain a simple cycle no longer than itself. To return to the original graph we use the stronger conclusion of the spectral argument that the chosen cycle projects to distinct vertices in the target.

**Case 1. $W<m/8$.** Apply (G3) with the unsubdivided $F$ as $Q$ to obtain a cubic graph on $2m$ vertices with $3m$ edges. Delete the $3W$ copies of light edges and successively peel vertices of degree zero or one until reaching the 2-core $Z$. Peeling a vertex of degree $d\le1$ increases $2(|E|-|V|)$ by $2(1-d)\ge0$. Immediately after the edge deletions this quantity equals $2m-6W>0$, so the 2-core is nonempty. In the 2-core it equals the number $a$ of degree-three vertices. Hence
$$ N\le2m,\quad a\ge2m-6W>5m/4,\quad 5a-2N\ge6m-30W>2m. $$
Let the target $J$ be $F$ with all light edges removed. Although the target can have isolated vertices and leaves, it is a subgraph of $F-R$ and has girth $>L$. The projection of $Z$ to $J$ is the restriction of the map above. Every simple cycle of length $t$ in $J$ has only weight-two edges in $F$, so Section 1.3 gives length $2t$ in the original graph.

**Case 2. $W\ge m/8$ and $W-5r\ge m/100$.** Subdivide each weight-two edge of $F$ once with a distinct new vertex, and delete $R$. Call the resulting graph $Q$. It is a subdivision of $F-R$ and is simple of girth $>L$. Every subdivision vertex has degree two. Among the old vertices only the $2r$ endpoints of $R$ drop from degree three to two. Thus
$$ M=2m-W-r,\quad b=m-W+2r. $$
Take $Z=Z_0$ as in (G3), with target $J=Q$. This gives
$$ N=5m-3W,\quad a=2m-6r,\quad 5a-2N=6(W-5r)\ge6m/100. \tag{G4} $$
In a simple cycle of length $t$ in $J$ there is at least one base vertex since subdivision vertices are pairwise nonadjacent. A visit to a subdivision vertex uses both incident edges. Split the cycle at its base vertices into single edges and complete two-edge paths. The pieces correspond to distinct base edges, since each base edge has its own realization and the cycle repeats no edge. The retained base vertices are distinct as well. One base vertex would give a loop, and two would give parallel base edges, contrary to simplicity of $F$. Suppression therefore gives a simple cycle in $F-R$ of weight sum $t$. Section 1.3 realizes length $t$ in $G_0$.

**Case 3. $W\ge m/8$ and $0\le W-5r<m/100$.** Use the same target $Q$, split graph and map as in Case 2. The three equalities in (G4) persist, while the last inequality becomes $5a-2N\ge0$. From $5r>m/8-m/100=23m/200$ we get $r>m/50$. On each short cycle of $F$ at least two edges remain after excluding the selected edge and its two neighbors along the cycle. These are direct light $UU$ edges whose endpoints retain their degrees after removal of $R$. They miss the selected endpoints of their own cycle, and no selected low endpoint from another cycle belongs to this one. Both edges remain in $Q$ with both endpoint degrees at least three. Splitting gives three copies of each joining degree-three vertices directly. Different short cycles provide distinct edges, yielding at least $6r$ such copies.

Keep all components containing degree-three vertices, removing purely degree-two components from the support of the entropy distribution below. The support graph has $N'\le N$ vertices and still has $a$ degree-three vertices. From each degree-three port trace a chain through degree-two vertices to another degree-three port. Finiteness and internal degree two prevent entry into a cycle disconnected from the degree-three vertices. A chain occupies two ports, possibly at the same vertex. Write $\ell$ for its edge length in $Z$. The $3a/2$ chains have total length $N'+a/2$. At least $6r$ have length one. Their proportion $f$ and mean length $\bar\ell$ satisfy
$$ f\ge\frac{6r}{3a/2}\ge\frac{2r}{m}>1/25,
\qquad \bar\ell=\frac{2N'+a}{3a}\le\frac{2N+a}{3a}\le2. $$
The last bound is equivalent to $5a\ge2N$. Here we used $a=2m-6r\le2m$. Suppression permits loops and parallel edges, while the spectral matrix always acts on directed edges of the original simple core $Z$.

These are the two inputs to Part 2 in Case 3. Purely degree-two components can still be left in the core. The target and lifting rule are the same as in Case 2.

The cases exhaust $5r\le W\le m$. In the latter two, $r\le m/5$ gives $a\ge4m/5$, and the first case gives a larger lower bound. Thus in all cases $N\ge a\ge4m/5\ge2n/5$ and $N\le5m\le15n$. The multipliers in order are $c=2,1,1$. These conclusions apply in $G_0$, and each simple cycle in $G_0$ is a simple cycle in $G$.

## 2. Spectral growth on the directed edges of $Z$

Take the directed edges of the core from Part 1 as states. One state can follow another when their ends match and the second does not immediately reverse the first. We bound the spectral radius of the nonbacktracking matrix by counting open trajectories.

### 2.1. Entropy of finite transitions and matrix powers

Let $I$ be a nonempty finite set and $B\in\{0,1\}^{I\times I}$. Suppose $P_{ij}\ge0$, all row sums equal one, and $P_{ij}>0$ implies $B_{ij}=1$. Take $\pi_i\ge0$ with $\sum_i\pi_i=1$ satisfying $\sum_i\pi_iP_{ij}=\pi_j$, the stationarity condition. Omit zero-probability terms from all logarithms. In bits, set

$$H(\pi)=-\sum_{\pi_i>0}\pi_i\log_2\pi_i,\qquad
h=-\sum_{\pi_i>0}\pi_i\sum_{P_{ij}>0}P_{ij}\log_2 P_{ij}.$$

**Lemma.** We have $2^h\le\rho(B)$, where the spectral radius is the maximum modulus of the complex eigenvalues of $B$.

**Proof.** A trajectory with a distinguished start and $k$ transitions is $\gamma=(i_0,\ldots,i_k)$. Assign it mass

$$q_\gamma=\pi_{i_0}\prod_{t=0}^{k-1}P_{i_t i_{t+1}}.$$

Summing backwards using the row sums gives total mass one. For $k=0$ the product is empty and a trajectory is its initial state. The marginal at time $t$ is $\pi P^t=\pi$. At times $t,t+1$ the joint law at $(i,j)$ is $\pi_iP_{ij}$, since the prefix gives the mass at time $t$ and the conditional probabilities of all suffixes sum to one. Expanding the logarithm of the product on trajectories of positive mass and exchanging finite sums gives

$$-\sum_{q_\gamma>0}q_\gamma\log_2q_\gamma=H(\pi)+kh. \tag{E1}$$

At least one trajectory has positive mass. Write $L_k$ for their number. Concavity of the logarithm applied to $1/q_\gamma$ with weights $q_\gamma$ yields

$$\sum_{q_\gamma>0}q_\gamma\log_2(1/q_\gamma)
\le\log_2\!\left(\sum_{q_\gamma>0}q_\gamma/q_\gamma\right)=\log_2 L_k.$$

Every positive-mass trajectory uses transitions allowed by $B$. The identity $B^0$ counts one zero-step trajectory at each start. Splitting $(B^{k+1})_{ij}=\sum_v(B^k)_{iv}B_{vj}$ at the penultimate state $v$ shows that $(B^k)_{ij}$ counts all admissible trajectories from $i$ to $j$ in $k$ steps, allowing repetitions and arbitrary ends. Nonnegativity of the matrix entries gives, in the maximum absolute row-sum norm,

$$2^{H(\pi)+kh}\le L_k\le\sum_{i,j}(B^k)_{ij}
\le |I|\,\|B^k\|_\infty. \tag{E2}$$

Fix any real $u>\rho(B)$ and write $B=SJS^{-1}$ over the complex numbers. For a Jordan block $J_z=zI+D$ of size $s$, the nilpotent matrix $D$ has $D^s=0$, so

$$J_z^k=\sum_{j=0}^{\min(k,s-1)}\binom{k}{j}z^{k-j}D^j.$$

If $z=0$ the block power vanishes from $k=s$ onwards. For $z\ne0$, fix $j$. For $k\ge j$ the coefficient divided in modulus by $u^k$ is at most $|z|^{-j}k^j(|z|/u)^k$, with the value one used separately for $j=k=0$. This expression is bounded since $|z|/u<1$ and the ratio of consecutive positive terms tends to $|z|/u$. There are finitely many blocks and values of $j$. Conjugating back and using submultiplicativity of the row-sum norm gives $\|B^k\|_\infty\le C_u u^k$ for all $k$. For $k\ge1$ take $k$-th roots in (E2) and let $k\to\infty$ to obtain $2^h\le u$. Since $u>\rho(B)$ was arbitrary this proves the lemma. This argument allows disconnected state graphs, periodic transitions and states of zero stationary mass. It concerns open trajectories. We count closed walks by traces below.

**A real eigenvalue at the spectral radius.** Let $\rho=\rho(B)$. Choose a complex eigenvalue $z$ of modulus $\rho$ with nonzero eigenvector $v$, and take the componentwise absolute value $g=|v|$. By nonnegativity of $B$ and the triangle inequality, $Bg\ge |Bv|=\rho g$, hence $B^ng\ge\rho^ng$. For real $u>\rho$ define

$$y_u=\sum_{n=0}^{\infty}\frac{B^n g}{u^{n+1}}.$$

Choosing $\rho<u'<u$ in the Jordan estimate proves absolute convergence by comparison with a geometric series. Shifting the series gives $(uI-B)y_u=g$. The coordinatewise lower bound gives $y_u\ge g/(u-\rho)$, so $\|y_u\|_\infty\to\infty$ as $u\downarrow\rho$. The nonnegative unit vectors $y_u/\|y_u\|_\infty$ have a convergent subsequence as the parameter decreases to the spectral radius. Its limit has $y\ge0$ and $\|y\|_\infty=1$. Normalize the preceding identity and pass to the limit to obtain $By=\rho y$. Thus $\rho$ itself occurs in the sum over real eigenvalues even when the first eigenvalue chosen was complex.

### 2.2. Uniform transitions on the directed edges

Replace each undirected edge $uv$ by its two orientations $(u,v),(v,u)$. Let $I$ be the set of these directed edges. When the lemma is applied, $a>0$, so $I$ is nonempty. Write $\bar d=(v,u)$ for the reversal of $d=(u,v)$. Define

$$ B_Z(d,e)=\begin{cases}
1,& e=(v,w),\ e\ne\bar d,\\
0,&\text{otherwise.}
\end{cases}$$

The states of this zero-one matrix are directed edges. A sequence of $k$ transitions contains $k+1$ successive directed edges with immediate reversals forbidden. Under the uniform rule each admissible successor of $d=(u,v)$ receives $P(d,e)=1/(\deg(v)-1)$, and all other entries vanish. Put $\pi_d=1/|I|$. Each $e=(v,w)$ has exactly $\deg(v)-1$ predecessors and receives mass $1/(|I|(\deg(v)-1))$ from each, proving column balance.

Write $N=|V(Z)|$ and $a=|\{v:\deg(v)=3\}|$, so $|I|=2(N-a)+3a=2N+a$. The $3a$ edges entering degree-three vertices have two equiprobable successors and row entropy one. An edge entering a degree-two vertex has a unique successor and row entropy zero. The lemma gives

$$\log_2\rho(B_Z)\ge \frac{3a}{2N+a}
=\frac12+\frac{5a-2N}{2(2N+a)}. \tag{E3}$$

The uniform distribution on all directed edges remains stationary even when $Z$ is disconnected.

### 2.3. Unequal chain masses and transitions on original edges

Assume $a>0$. In each component containing a degree-three vertex, start along each half-edge at such a vertex and at each degree-two vertex take the unique nonbacktracking continuation until reaching another degree-three vertex. This terminates. If a degree-two vertex were revisited first, both edges of every vertex of the resulting cycle would belong to the cycle, leaving no edge by which the preceding part could have entered it. The final vertex can equal the initial one. Tracing in reverse gives the other end of the same undirected chain. Every edge of an active component belongs to exactly one chain. Write $E_*$ for the set of undirected chains, and $\ell_e\ge1$ for the number of original edges of a chain $e$. Suppression gives a cubic multigraph. A loop has two distinct half-edges, and parallel chains are labeled separately.

We have $|E_*|=3a/2$, since each degree-three vertex contributes three half-edges and each chain uses two. Put

$$\bar\ell=\frac{\sum_{e\in E_*}\ell_e}{|E_*|},\qquad
f=\frac{|\{e\in E_*:\ell_e=1\}|}{|E_*|}.$$

Take $0<\theta\le1/2$ and set $x_e=1+\theta\mathbf1_{\{\ell_e=1\}}$. Give both orientations of every **original edge** in chain $e$ mass $x_e$ and assign mass zero in purely degree-two components. The total mass is $Q=2\sum_{e\in E_*}\ell_e x_e>0$. Normalizing by $Q$ gives the probability distribution $\pi$.

At a degree-two vertex set $P$ equal to one on the unique admissible successor, also specifying stochastic rows for zero-mass states. At a degree-three vertex label the half-edges $i,j,k$ and denote the masses of their chains by $x_i,x_j,x_k$. Arrival through $i$ means that the original directed edge points along $i$ toward the vertex. Departure through $j$ uses the original edge pointing away along $j$. For $i\ne j$ define the unnormalized flow and conditional probability by

$$F_{ij}=\frac{x_i+x_j-x_k}{2},\qquad P_{ij}=F_{ij}/x_i.$$

Assign zero to reversals and to edges that do not meet. Since all masses lie in $[1,1+\theta]$, we have $F_{ij}\ge(1-\theta)/2>0$. In row $i$, $F_{ij}+F_{ik}=x_i$. In column $j$, symmetry $F_{ij}=F_{ji}$ gives $F_{ij}+F_{kj}=x_j$. Thus each departing directed edge receives its prescribed mass. At a degree-two vertex the incoming and outgoing edges are on the same chain and carry equal flow. Hence $\pi P=\pi$, and all positive transitions lie in the support of $B_Z$. The two half-edges of a loop are distinct ports. A reversal through the same half-edge is forbidden, while departure through the other port is allowed.

**Entropy loss and branching frequency.**

For arrival through $i$ the two successor probabilities are $1/2\pm u$ with $|u|=|x_j-x_k|/(2x_i)\le\theta/2\le1/4$. Let $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$. We have $H_2(1/2)=1$ and $H_2'(1/2)=0$, and on $[1/4,3/4]$

$$H_2''(p)=-\frac{1}{(\ln2)p(1-p)}\ge -\frac{16}{3\ln2}.$$

Taylor's theorem with this lower bound on the second derivative gives each row entering a degree-three vertex entropy at least $1-8u^2/(3\ln2)\ge1-\theta^2$. The last inequality uses $\ln2>2/3$. Indeed $1/x$ is strictly convex on $[1,2]$, and its tangent at $3/2$ has integral $2/3$, strictly less than the integral of the function. Each undirected chain has two original directed edges arriving at degree-three ends, both of mass $x_e$. This includes the two orientations of a unit chain and the two distinct incidences of a loop. Hence the stationary probability of entering a degree-three vertex is

$$\frac{2\sum_e x_e}{Q}
=\frac{1+\theta f}{\bar\ell+\theta f}.$$

The term $\theta f$ in the denominator occurs because only chains with $\ell_e=1$ receive extra weight. Steps entering degree-two vertices contribute zero entropy. Counting entropy per step in the original graph gives

$$\log_2\rho(B_Z)\ge h\ge
\frac{(1-\theta^2)(1+\theta f)}{\bar\ell+\theta f}. \tag{E4}$$

**Integer flows on directed edges.**

For the value $\theta=1/200$ used here, set $b_e=\mathbf1_{\{\ell_e=1\}}$. Give each original directed edge of an active chain integer weight $w_d=2(200+b_e)$ and all directed edges in purely degree-two components weight zero. Define a nonnegative integer flow table $T$ with both indices in $I$.

| Head of the current directed edge | Nonzero entries of $T_{d,e'}$ |
|---|---|
| Degree-two vertex in an active component | The unique admissible successor $e'$ receives $w_d$ |
| Degree-three vertex entered along half-edge $i$ | The successor along another half-edge $j$ receives $200+b_i+b_j-b_k$, where $k$ is the remaining half-edge |
| Vertex in a purely degree-two component | The row vanishes |

Unlisted entries are zero. At a degree-three vertex the two outflows sum to $400+2b_i=w_d$ and the two inflows to $400+2b_j=w_{e'}$. At a degree-two vertex this follows from the constant weight on its chain. Row and column sums thus equal the same vector $w$. Take $\pi_d=w_d/\sum_c w_c$. When $w_d>0$ set $P_{d,e'}=T_{d,e'}/w_d$, and when $w_d=0$ assign probability one to the unique admissible successor. This defines zero-mass rows without division by zero. The support of $T$ lies entrywise in $B_Z$, so (E1)–(E4) apply directly to these finite matrices.

### 2.4. A common spectral bound for the three cases

Case 1 gives $5a-2N>2m$ and $2(2N+a)\le12m$, hence $\log_2\rho(B_Z)>1/2+1/6$ by (E3). Case 2 gives $5a-2N\ge6m/100$ and $2(2N+a)\le24m$, so $\log_2\rho(B_Z)\ge1/2+1/400$. In Case 3, Section 1.4 established $f>1/25$ and $\bar\ell\le2$.

In Case 3 bound $\bar\ell$ by two in the denominator of (E4). For $f\ge0$ the fraction $(1+\theta f)/(2+\theta f)=1-1/(2+\theta f)$ increases with $f$. Substitution of $f=1/25$ and $\theta=1/200$ gives

$$\frac{(1-\theta^2)(1+\theta/25)}{2+\theta/25}
-\left(\frac12+\frac1{40000}\right)
=\frac{39999\cdot5001-20001\cdot10001}{40000\cdot10001}
=\frac{4998}{40000\cdot10001}>0.$$

The excess in the first two cases is also strictly greater than $1/40000$. All three original directed-edge matrices therefore satisfy the common spectral bound.

## 3. Fiber moments, closed-walk counts and simple projections

**Lemma.** Let $Z$ be a finite simple graph on $N$ vertices, each of degree two or three. Let $\pi:Z\to J$ be a homomorphism into a simple graph $J$ such that the distinct neighbors of each vertex $x$ have distinct images under $\pi$. Write $B$ for the nonbacktracking matrix on the directed edges of $Z$. Suppose

$$
\rho(B)\ge\alpha=2^{1/2+1/40000},\qquad
g(J)\ge 200000\log_2\log_2 N.
$$

Set $K=160000$. For sufficiently large $N$, each even integer $t\in[K\log_2 N,2K\log_2 N]$ is the length of a simple cycle in $Z$ whose projection to $J$ is simple. Section 3.6 gives an explicit threshold for $N$. Both $Z$ and $J$ may be disconnected. The fibers need not have equal sizes, and all sums over fibers range over the finite image $\pi(V(Z))$.

### 3.1. Directed-edge traces and the moduli of nonreal eigenvalues

Write a directed edge as $(u,v)$ and its reversal as $(v,u)$. On directed edges define

$$
B_{(u,v),(x,y)}=\mathbf 1_{\{v=x,\ y\ne u\}} .
$$

Put $T_j=2^{-j}\operatorname{tr}B^j$ for $j\ge1$. Expanding the trace counts oriented sequences $d_0,\ldots,d_{j-1}$ with a distinguished starting directed edge, in which $d_\ell$ can be followed by $d_{\ell+1\bmod j}$. Immediate reversal is forbidden also at the seam from the last edge to the first. We retain the initial time and count labeled sequences as in the matrix product, without dividing by cyclic shifts or reversal, including when the sequence has a shorter period. Each sequence receives weight $2^{-j}$.

Write $A_Z$ for the real symmetric adjacency matrix and $\mathcal D_Z$ for the diagonal degree matrix. For each complex eigenvalue $z$ of $B$ take a nonzero right eigenvector $f$ and put $a_u=\sum_{v\sim u} f(u,v)$. For each directed edge,

$$
z f(u,v)=a_v-f(v,u),\qquad
(z^2-1) f(u,v)=z a_v-a_u .
$$

When $z\ne\pm1$ we have $a\ne0$, since otherwise the second identity would force $f=0$. Summing over the neighbors of a fixed $u$ gives $(z^2 I-z A_Z+\mathcal D_Z-I)a=0$. Multiplication on the left by $a^*/\|a\|^2$ yields

$$z^2-z\,\frac{a^*A_Za}{\|a\|^2}
          +\frac{a^*(\mathcal D_Z-I)a}{\|a\|^2}=0.$$

Both coefficients are real and the constant term lies in $[1,2]$. If $z$ is nonreal, the other root is $\bar z$ and consequently $|z|^2\le2$. This used only the degree bounds and the eigenvector equation.

Put $\kappa=2^{-1/2}$ and $a_0=\alpha/2$. Counting the eigenvalues of $B$ with algebraic multiplicity, let

$$D_t=\sum_{z\text{ a real eigenvalue of }B} |z/2|^t.$$

By Part 2 the spectral radius of the nonnegative matrix $B$ is itself a real eigenvalue. Thus $D_t\ge a_0^t$. Triangularization expresses the trace of the matrix power as the sum of the $t$-th powers of all eigenvalues, including their multiplicities in Jordan blocks. The dimension of $B$ is $2|E(Z)|\le3N$, normalized nonreal eigenvalues have modulus at most $\kappa$, and $t$ is even. Hence

$$
T_t\ge D_t-3N\kappa^t . \tag{F1}
$$

### 3.2. Finite cubic completion and path polynomials

Fix such a $t$ and take $N\ge4$, so $t\ge4$. At each degree-two vertex of $Z$ attach a new neighbor and grow a full binary tree until its leaves are at distance $t+1$ from that core vertex. Use separate new vertices in different trees. Join all new leaves in one simple cycle, possible because each tree has $2^t$ leaves. The resulting $Y$ is finite, simple and cubic. If there are no degree-two vertices, take $Y=Z$. An internally nonbacktracking walk between vertices of $Z$ with length at most $t$ stays entirely in $Z$. Upon entering a tree it must descend at each step until reaching the leaf layer, which already requires $t+1$ steps from the core. The completion $Y$ and its spectrum may depend on $t$. The bounds below are independent of $|Y|$.

Write $A=A_Y$. In a walk from $x$ to $y$ with $j$ steps we forbid internal reversals, while allowing reversal at the seam when $x=y$. Its count is $P_j(A)_{xy}$, where

$$P_0=1,\quad P_1=X,\quad P_2=X^2-3,\qquad
P_j=XP_{j-1}-2P_{j-2}\quad(j\ge3).$$

Indeed, prepend an edge to an admissible walk. For $j=2$ each vertex has three immediately reversing two-step walks. For $j\ge3$, removing the first two reversing steps leaves a path with a first edge. The deleted first edge has two choices other than that first edge of the remaining path. This accounts for subtracting $2P_{j-2}$.

Choose a real orthonormal eigenbasis $(e_k)$ of $A$ with eigenvalues $\lambda_k$. Applying the adjacency equation at a coordinate of maximum absolute value gives $|\lambda_k|\le3$, since there are exactly three neighbors. For each $\lambda$ let $z_1,z_2$ be the roots of $z^2-\lambda z+2=0$ ordered by $|z_1|\ge|z_2|$. Put

$$
a(\lambda)=|z_1|/2,\qquad
s=2^{-1/2+1/160000},\qquad
b(\lambda)=\max\{a(\lambda),s\},\qquad
p_j(\lambda)=2^{-j}P_j(\lambda).
$$

We have $\kappa<s<a_0$. The product of the roots is two, so $a(\lambda)\ge\kappa$. When the roots are nonreal conjugates both have modulus $\sqrt2$. For real roots the larger modulus is $(|\lambda|+\sqrt{\lambda^2-8})/2\le2$, giving $a(\lambda)\le1$. With $Q_j=\sum_{i=0}^j z_1^{j-i}z_2^i$ we have $Q_0=1,Q_1=\lambda$ and the same second-order recurrence as for $P_j$. Moreover $P_j(\lambda)=Q_j-Q_{j-2}$ for $j\ge2$, also at a repeated root. We need two scalar bounds for the local moments and the long walks.

* If $|\lambda|>2\sqrt2$ the roots are real with the same sign. Thus $|Q_j|\ge |z_1|^j$ and $|Q_{j-2}|\le |Q_j|/|z_1|^2\le|Q_j|/2$, giving $|p_j(\lambda)|\ge a(\lambda)^j/2$. For even $j$ this yields $p_j(\lambda)\ge a(\lambda)^j/2$. For $j=1$ the absolute-value lower bound follows from $\lambda=z_1+z_2$. When $|\lambda|\le2\sqrt2$ both moduli equal $\sqrt2$ and $a(\lambda)=\kappa$.
* For all $\lambda$ and $j\ge1$ we have $|p_j(\lambda)|\le C_s b(\lambda)^j$, with the choice

$$ C_s=\frac{2}{(1-\sqrt{\kappa/s})^2}. \tag{F2} $$

For the second bound set $\sigma=\sqrt{\kappa s}$. If $a\ge\sigma$ then $|z_2/z_1|=\kappa^2/a^2\le\kappa/s<1$ and summing the geometric progression gives $|Q_j|/2^j\le a^j/(1-\kappa/s)$. If $a<\sigma$ then $|Q_j|/2^j\le(j+1)a^j\le b^j/(1-\sqrt{\kappa/s})^2$ by the positive series $\sum_{j\ge0}(j+1)x^j=(1-x)^{-2}$. The latter constant covers both cases. For $j\ge2$ the corresponding bound for $Q_{j-2}$ divided by $2^j$ has the additional factor $1/(4b^2)\le1/2$ relative to the bound in $b^j$. This proves (F2).

### 3.3. Bounding the spectral sum by the dimension of the core

Let $F$ be the orthogonal projection onto the core coordinates in $\mathbb R^{V(Y)}$. Set

$$w_k=\|F e_k\|^2,\qquad b_k=b(\lambda_k),\qquad
S_j=\sum_k w_k b_k^j,\qquad
L_t=2^{-t}\sum_{x\in V(Z)}P_t(A)_{xx}=\sum_k w_k p_t(\lambda_k).$$

Since $\operatorname{tr}F=N$, we have $\sum_k w_k=N$. On the outer band $|\lambda|>2\sqrt2$ the lower bound for even $t$ gives $b^t\le2p_t+s^t$. On the remaining spectrum $b=s$, and (F2) gives $b^t\le2p_t+(1+2C_s)s^t$. Thus

$$ S_t\le2L_t+(1+2C_s)Ns^t .\tag{F3}$$

Consider a core closed walk counted by $L_t$. If its first and last edges are reversals, remove both and repeat until the seam no longer reverses. Some edges remain, since otherwise the middle edges of the original walk would already be reversals. The remaining walk is rooted, oriented and cyclically nonbacktracking, of length $t-2q>0$ with $0\le q<t/2$. Fix the remaining walk. For $q\ge1$ restore its tail outward from the root. The first edge must avoid the two distinct seam edges, so it has at most one choice, and subsequent edges each have at most two. The restored tail determines the initial vertex and entire original sequence. Thus the normalized contribution for $q$ is at most $2^{-q}T_{t-2q}$, using $2^{q-1}\le 2^q$ when $q\ge1$. Hence

$$ L_t\le\sum_{0\le q<t/2} 2^{-q}T_{t-2q} .\tag{F4}$$

Expand each trace on the right in the eigenvalues of $B$. A root with modulus divided by two at least $s$ must be real. Its contribution to (F4) is at most $G_s |z/2|^t$. Each remaining root contributes at most $G_s s^t$ in absolute value. Both bounds follow by summing $\sum_{q\ge0}(2s^2)^{-q}$, with

$$G_s=(1-1/(2s^2))^{-1}.$$

Summing over at most $3N$ roots and substituting (F4) into (F3) gives

$$
S_t\le2G_sD_t+(6G_s+1+2C_s)Ns^t . \tag{F5}
$$

For the values $K,t$ of this lemma, $s/a_0=2^{-3/160000}$, so $Ns^t/D_t\le N(s/a_0)^t\le N^{-2}$. We can therefore take

$$
M_s=8G_s+1+2C_s,\qquad S_t\le M_s D_t,\qquad
T_t\ge(1-3N^{-2})D_t .\tag{F6}
$$

The last inequality follows from (F1) and $\kappa<s$.

### 3.4. Orthogonality of rows belonging to one fiber

The finite graph $Z$ has minimum degree two and contains a cycle. Local injectivity preserves internal nonbacktracking under projection. Every positive-length internally nonbacktracking closed walk in a simple graph contains a simple cycle. Indeed, choose repeated vertices at distinct times with the smallest positive difference. The intervening segment has no further repetition. Simplicity excludes length one and internal nonbacktracking excludes length two. Thus the ordinary girth $g$ of $J$ is finite.

A collision means equality of the projected vertices at two times $0\le i<j<t$. The final return to the initial vertex is excluded from this count. Cutting a cyclically nonbacktracking walk at these times gives two internally nonbacktracking segments, even if one wraps around the initial time. They both close in $J$ and have length at least $g$. If $t<2g$, (F6) gives positive mass and there are no collisions. Assume henceforth $t\ge2g$ and put

$$r=\lfloor(g-1)/2\rfloor,\qquad h=2r,\qquad g-2\le h<g.$$

For $v\in\pi(V(Z))$ let $F_v$ be the orthogonal projection onto the core coordinates $\pi^{-1}(v)$, zero on the attached trees. These projections are pairwise orthogonal and $\sum_v F_v=F$. Fix $v$ and take two internally nonbacktracking walks of length $r$ starting in its fiber, with endpoints anywhere in $Y$. If the endpoints coincide, concatenate the first walk with the reverse of the second and cancel the common suffix edge by edge. If everything cancels, the two walks with their starts agree. Otherwise the remaining internally nonbacktracking walk has positive length at most $2r=h\le t$ and both ends in the core fiber. By Section 3.2 it stays in $Z$. Its projection is an internally nonbacktracking closed walk in $J$, giving a simple cycle of length at most $h<g$. This is impossible. No extension of the projection to the added tree vertices in the target $J$ is needed.

Thus in $P_r(A)$ each row of the fiber contains $3\cdot2^{r-1}$ entries equal to one and all other entries zero. Distinct rows of that fiber have disjoint supports. Here $r\ge1$, and the count of walks uses the cubic degrees of $Y$. The path matrix is symmetric, so its row inner products give

$$ F_v P_r(A)^2 F_v=3\cdot2^{r-1}F_v . \tag{F7}$$

Define $b(A)e_k=b_k e_k$. The first bound of Section 3.2 gives $a^h\le4p_r(\lambda)^2$ on the outer band, and $a^h=\kappa^h$ on the inner band. Hence $b^h\le s^h+\kappa^h+4p_r^2$ throughout the spectrum. Compare the quadratic forms in the common eigenbasis, compress on both sides by $F_v$ and apply (F7) to obtain

$$
F_v b(A)^h F_v
\preceq \big(s^h+\kappa^h+4\cdot 2^{-2r}\cdot3\cdot2^{r-1}\big)F_v
= (s^h+7\kappa^h)F_v
\preceq8s^h F_v . \tag{F8}
$$

Here $M\preceq Q$ means that $Q-M$ is positive semidefinite. Compression preserves this order on quadratic forms.

### 3.5. Cutting a projection collision into two traces

Choose a time and a positive gap $i<t$ to a second collision time, and put $j=t-i$. Cyclic shift acts bijectively on walk sequences with a distinguished initial directed edge. Shift the first cut to time zero. The cuts correspond to vertices $x,y$ in the fiber of some $v$, possibly with $x=y$. Dropping seam restrictions at both cuts gives a walk from $x$ to $y$ in $i$ steps and another from $y$ to $x$ in $j$ steps. Together with the specified time these records determine the original sequence. Write $\widehat P_i=2^{-i}P_i(A)$. The normalized mass of collisions at this pair of times is at most

$$
\sum_v\sum_{x,y\in\pi^{-1}(v)}\widehat P_i(x,y)\widehat P_j(y,x)
=\sum_v\operatorname{tr}(F_v\widehat P_iF_v\widehat P_j). \tag{F9}
$$

The two normalization factors multiply to $2^{-t}$. Define

$$H_{kl}=\sum_v|\langle e_k,F_v e_l\rangle|^2 .$$

This matrix is real, symmetric and entrywise nonnegative. In the spectral basis use $\widehat P_j=\sum_k p_j(\lambda_k)e_k e_k^{\mathsf T}$ for each path polynomial. The right-hand side of (F9) equals $\sum_{k,l}H_{kl}p_i(\lambda_k)p_j(\lambda_l)$. Although an individual $p_i$ can be negative, the count is nonnegative. Taking absolute values term by term and applying (F2) bounds it by $C_s^2\sum_{k,l} H_{kl} b_k^i b_l^j$. Completeness of the eigenbasis and (F8) give

$$
\sum_l H_{kl}b_l^h
=\sum_v\langle F_v e_k,b(A)^h F_v e_k\rangle
\le8s^h\sum_v\|F_v e_k\|^2
=8s^h w_k . \tag{F10}
$$

Since $i,j\ge g>h$, write $i=h+u,j=h+v'$ with $u,v'\ge0$. For $x,y>0$ we have $(x^u-y^u)(x^{v'}-y^{v'})\ge0$. Multiplying by $x^h y^h$ and expanding gives

$$x^iy^j+y^ix^j\le x^{t-h}y^h+y^{t-h}x^h.$$

Substitute $x=b_k,y=b_l$, multiply by $H_{kl}$ and sum. Symmetry gives $\sum_{k,l}H_{kl}b_k^i b_l^j\le\sum_{k,l}H_{kl}b_k^{t-h}b_l^h\le8s^h S_{t-h}$, the last inequality by (F10). There are at most $t(t-1)<t^2$ choices of time and gap, and counting a walk repeatedly only increases the upper bound. Writing $\mathcal B_t$ for the normalized count of cyclically nonbacktracking closed walks with at least one projection collision gives

$$
\mathcal B_t\le8C_s^2 t^2s^h S_{t-h},\qquad
S_{t-h}=\sum_k(w_k b_k^t)^{1-h/t}w_k^{h/t}
\le S_t^{1-h/t}N^{h/t}. \tag{F11}
$$

The last step is Hölder's inequality with $0<h/t<1$. By (F6), $M_s\ge1$, $D_t\ge a_0^t$ and $N^{1/t}\le2^{1/K}$, (F11) becomes

$$
\frac{\mathcal B_t}{D_t}
\le A_s t^2\beta^h,\qquad
A_s=8C_s^2 M_s,\qquad
\beta=\frac{s\,2^{1/K}}{a_0}=2^{-1/80000}. \tag{F12}
$$

### 3.6. A simple cycle after subtracting all collisions

When $t\ge2g$ we have $h\ge200000\log_2\log_2 N-2$, so

$$
\frac{\mathcal B_t}{D_t}
\le A_s(2K)^2\,2^{1/40000}(\log_2 N)^{-1/2}.
$$

Choose the sufficient threshold

$$
N_*=\left\lceil\max\!\left\{4,\
2^{[\,4A_s(2K)^2\,2^{1/40000}\,]^2}\right\}\right\rceil .
$$

If $N\ge N_*$ then $\mathcal B_t\le D_t/4$. For $t<2g$ we already have $\mathcal B_t=0$. In both cases the total normalized mass is $T_t\ge(1-3N^{-2})D_t\ge13D_t/16$, with $D_t>0$. Some sequence therefore has no collision. Its times $0,\ldots,t-1$ give $t$ distinct vertices in $J$ and hence also in $Z$. The original sequence supplies the closing edge, giving simple cycles of length $t$ in both graphs. A separate completion may be used for each $t$. The estimates depend only on $N$ and the chosen constants, and hence apply to every even integer in the interval.

## 4. The order threshold and the cycle in the original graph

Fix $n_0=2^{\,2^{400}}$. We check that the constants from Part 3 apply to every $n\ge n_0$. The function $x\mapsto1-2^{-x}$ is concave on $[0,1]$ with endpoint values zero and $1/2$. Consequently $1-2^{-x}\ge x/2$ throughout that interval. Substituting $x=1/320000$ and $x=1/80000$ into (F2) and the geometric series for tail removal, respectively, gives

$$C_s\le2\cdot640000^2<2^{40},\qquad G_s\le160000<2^{18}.$$

Thus $M_s=8G_s+1+2C_s<2^{42}$ and $A_s=8C_s^2M_s<2^{125}$. Since $2K=320000<2^{19}$ we obtain $4A_s(2K)^2 2^{1/40000}<2^{166}$. The threshold of Section 3.6 satisfies $N_*\le 2^{2^{332}}$, including after taking the ceiling since the upper bound is an integer.

For any $G$ satisfying the hypotheses of the theorem take

$$L=\left\lceil200000\log_2\log_2(15n)\right\rceil .$$

Since $n\ge15$, we have $\log_2(15n)\le2\log_2 n$ and hence $\log_2\log_2(15n)\le1+\log_2\log_2 n$. Also $\log_2\log_2 n\ge400$, so $L\ge5$ and
$$4L+4\le800000\log_2\log_2 n+800008\le10^6\log_2\log_2 n.$$
Thus the forbidden-even-length assumption in Part 1 follows from the original hypothesis. Take $Z,J,\phi,c$ from that construction. We have $N\le15n$, hence $g(J)>L\ge200000\log_2\log_2 N$, and also $N\ge 2n/5\ge\sqrt n\ge 2^{\,2^{399}}\ge N_*$. Part 2 provides the required spectral bound for this $Z$. Choosing $L$ before constructing the graphs imposes no circular order condition.

Put $x=160000\log_2 N$ and take the smallest nonnegative integer $k$ with $2^k\ge x$. We have $k\ge2$ since $x>3$. By minimality $2^{k-1}<x$, so $t=2^k$ satisfies $x\le t<2x$, making it an admissible even integer in Part 3. Specifically (F6), (F12) and Section 3.6 give
$$2^t(T_t-\mathcal B_t)\ \ge\ 2^t(13/16-1/4)D_t>0.$$
The left side counts closed walks with a distinguished initial time and no projection collision. Take the vertices $z_0,\ldots,z_{t-1},z_t=z_0$ of one such walk and set $y_i=\phi(z_i)$. The edges $y_i y_{i+1}$ exist modulo $t$, and $y_0,\ldots,y_{t-1}$ are pairwise distinct. This gives a simple cycle of length exactly $t$ in $J$ by the witness convention above.

In Case 1 take the base edges in the cyclic order $y_0,\ldots,y_{t-1}$. All have weight two. In Cases 2 and 3 remove the subdivision vertices from this sequence, restoring each base edge in order with weight equal to the number of steps it replaced. Section 1.4 gives a simple base cycle in either construction. Choose the integer increments as in Section 1.3 and use the port table of Section 1.2 to concatenate a closed walk in $G_0$. It has exactly $ct$ edges and no repetition other than the final return. Since $G_0$ is spanning, the same edges give a simple cycle in $G$. For $c=1$ take exponent $k$, and for $c=2$ take $k+1$. Both exponents are at least two. This proves the theorem. ∎

## Checks on finite examples

- **Contraction and lifting.** Take the cube as base graph with vertices numbered $0,\ldots,7$ in binary. Replace $5,6$ by all-low triangles. Vertices $1,2$ are petals at anchor $0$, while $3,7$ are petals sharing a suppressed high vertex. Vertex $4$ is an ordinary anchor. Within each block, attach real ports in increasing order of neighbor number to the successively labeled low corners. The graph has 17 vertices and 27 edges. Enumerating cycles separately in the original and base graphs and projecting the original cycles by vertex blocks realizes the entire integer interval (G2), including the weight sum, for each of the 28 simple base cycles. Two base cycles use all four types of passage in the table.
- **Critical count in Case 3.** Take three pentagons each labeled $0,\ldots,4$. Add five vertices of type $T$ and join the one indexed by $i$ to the vertex labeled $i$ in each pentagon. Expand every $T$ to a triangle in the original graph. The only base cycles of length at most five are the three pentagons. Select the edge between $0,1$ on each. Subdivision and splitting give $m=30,W=15,r=3,M=42,b=21,N=105,a=42$. The degree surplus in the uniform entropy estimate satisfies $5a-2N=0$. There are 63 chains, of which 18 have length one. For each base edge the three copies at each endpoint are paired in increasing order of copy index. This checks the critical count where the tilted flow is needed.
- **Fibers and seams.** Index point vertices $u_j$ and line vertices $v_j$ by $\mathbb Z/7$. Join $v_j$ to $u_j,u_{j+1},u_{j+3}$, then subdivide $u_0v_0$ to obtain the target $J$. Take two copies of its vertices. Join corresponding edges within layers except for $u_1v_1$, whose copies cross between layers. Delete $u_3$ in the second layer. The resulting $Z$ has 29 vertices and 82 directed edges, with fibers of sizes one and two. At $t=12$ the directed-edge recurrence for $\operatorname{tr}B^{12}$ and direct enumeration checking each seam both give 3,696. Of these, 192 have simple projections and 3,504 have collisions. Dropping the two seam restrictions gives an unnormalized upper bound of 46,848. For $r=2$ the two-step walks in the completion have six distinct endpoints per row, and different rows of a fiber have disjoint supports, as in (F7).

These examples check the local expansions, the critical case and the trace counting conventions, respectively.

### Lean verification

Lean 4.24.0 verifies `Erdos64.HighEvenGirth.theorem_four : ExplicitStatement`. Its input is an arbitrary simple graph on `Fin n`, the bound $n\ge 2^{2^{400}}$, minimum degree at least three and the even-cycle restriction in the theorem. Its conclusion `HasPowerCycle G` gives an exponent $k\ge2$ and a `Walk.IsCycle` of length exactly $2^k$ in the original graph. From the Lean directory, `lake build Erdos64.TheoremFour` checks the theorem. Importing `Erdos64` and inspecting the axioms of the declaration gives `propext`, `Classical.choice` and `Quot.sound`. [Theorem](../lean/Erdos64/TheoremFour.lean) · [Definitions](../lean/Erdos64/HighEvenGirth.lean)

- An edge-minimal spanning subgraph of the input graph yields the contracted graph. Every short base cycle lifts to a cycle of at most twice its length meeting the blocks it visits. A short cycle passing through a low triangle corner and the original triangle would force a forbidden even cycle. Thus short base cycles use only anchors, and one light edge with two degree-three ends can be chosen per cycle. The selected edges form a matching. [Short base cycles](../lean/Erdos64/ShortBottom.lean) · [Selection and edge counts](../lean/Erdos64/ShortCyclePacking.lean) · [Lifting with exact weights](../lean/Erdos64/SimpleBottom.lean)
- The three cases establish the counts on the graphs actually obtained by deletion, splitting and peeling. Transitions on their directed edges then give the spectral-radius bound. [Three cases](../lean/Erdos64/PackingApplication.lean) · [Weighted counts](../lean/Erdos64/WeightedCore.lean) · [Stationary transitions](../lean/Erdos64/SpectralGrowth.lean)
- The formalization groups coordinates at the same depths of the completion trees into a finite real symmetric matrix. Induction on the number of steps shows that its core coordinates count nonbacktracking walks in the original graph. A spectral basis, fiber compressions and the collision estimate on that matrix give a simple cycle for each even length in the target interval. The chosen power of two then lifts to the original graph with the multiplier prescribed by its case. [Finite matrix and walk counts](../lean/Erdos64/PathDilation.lean) · [Collision moments](../lean/Erdos64/DilationMoments.lean) · [Simple cycles in the interval](../lean/Erdos64/ProjectedEvenInterval.lean)

[Ordinary-girth and bipartite corollaries](../lean/Erdos64/OrdinaryGirth.lean) have separate formal statements.
