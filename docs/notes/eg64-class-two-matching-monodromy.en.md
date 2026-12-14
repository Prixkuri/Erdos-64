# Class-two nilpotent monodromy of three-matching graphs

[中文原文](eg64-class-two-matching-monodromy.zh.md) · [Catalogue](../library.en.md#n051) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Suppose a finite connected simple cubic bipartite graph has a proper three-edge-coloring whose monodromy group has nilpotency class at most two. Then the graph contains a simple cycle of length $4,8,16,32,64,128$ or $256$. Nontrivial point stabilizers are allowed. This note retains the bound 256 obtained via arbitrary regular abelian covers. For the class-two monodromy hypothesis see also the [sharp bound of 16](eg64-class-two-large-abelian-handcuff.en.md).

Use the first color's perfect matching to pair the left and right sides and label both by $\Omega$. The three right neighbors of a left vertex $u$ are $u,ua,ub$ where $a,b$ are permutations acting on the right. Connectivity makes $P=\langle a,b\rangle$ transitive on $\Omega$. Take a point stabilizer $H$. Thus $\Omega=H\backslash P$ and the conjugate stabilizers have trivial intersection.

Put $Z=[P,P]$. The nilpotency class assumption makes $Z$ central. Put $c=bab^{-1}a^{-1}$. Then $Z=\langle c\rangle$ since the two generators commute modulo this central element. In particular $H\cap Z=1$ as every element in the intersection fixes all points. The subgroup $HZ$ is normal as the preimage of the image of $H$ in the abelianization. Put $A=P/HZ$.

**The quotient labels are still distinct.** The original labels are $\{1,a,b\}$. Suppose $s_i,s_j$ agree in $A$. Put $x=s_i s_j^{-1}$, call the other label $s_k$ and put $y=s_k s_j^{-1}$. Since $1$ was among the original labels, $x,y$ still generate $P$. For this generating pair $c'=yxy^{-1}x^{-1}$ also generates $Z$. As $x\in HZ$ write $x=h(c')^d$ for $h\in H$. Thus

$$y^{-d}xy^d=x(c')^{-d}=h.$$

The point $H y^{-d}$ is fixed by $x$. The colors $s_i,s_j$ from that point reach the same right vertex, contrary to simplicity. This includes the case $Z=1$.

**Projection to the abelian quotient.** Send $Hg$ on both sides to $gHZ\in A$. The quotient is the cubic Haar graph on $A$ with labels $1,\bar a,\bar b$. Since they are distinct, the projection bijects incident edges at each vertex. The central cyclic group $Z$ acts on both sides by $Hg\mapsto Hgz$ preserving each edge color. This action is free and transitive on each fiber as $HZg=HgZ$. Thus the projection is a cyclic regular cover, even when the original cover over the two-vertex base with three parallel edges is nonregular.

Every regular abelian cover of a finite abelian three-label Haar graph with distinct labels has a simple cycle of power-of-two length at most 256. The full local classification used here is listed below. See [subgraphs of abelian quotients and the covering argument](metabelian-haar.zh.md). Restricting the preimage of a finite connected subgraph to one component still gives a regular cover with abelian deck group.

| Subgraph in the quotient | Power-of-two length bound upstairs |
|---|---:|
| Three internally vertex-disjoint paths of equal length $D=2,4,8,16$ with common ends | $16D$ |
| Four-cell ladder | 32 |
| $K_4$ or a four-cell ladder with each edge replaced by a two-step path | 32 or 64 respectively |
| Eight-column three-label patch | 32 |
| Cube or three consecutive squares | 16 |

For the first row contract lifts of the three paths to three matchings between two fibers. If two matchings coincide, the two paths directly form a simple cycle of length $2D$. Otherwise we obtain a smaller abelian three-label graph with a 4-, 8- or 16-cycle. Each expanded step has length $D$ and these segments have disjoint interiors. The other rows use the corresponding local cover certificates or length-doubling subdivisions. The maximum bound is $16\cdot16=256$. See the [short cycle proof for abelian three-label graphs](involutions.zh.md) and the [local abelian cover certificates](abelian-quotients.en.md).

**Reproduction.** Run in `computations/`.

```powershell
python metabelian_haar_quotients.py
node verify-abelian-quotients.mjs abelian-haar013.json abelian-ladder-4.json abelian-k4.json abelian-cube.json abelian-three-squares.json
```

The first command checks 186 relation-lattice states and 911 distinct successor transitions after deduplication. In 16 states labels coincide, excluded by the conjugacy argument above. The second command replays each local covering certificate with the following counts.

| Certificate | States | Collision checks |
|---|---:|---:|
| Eight-column three-label patch | 102 | 981 |
| Four-cell ladder | 68 | 358 |
| $K_4$ | 30 | 181 |
| Cube | 11 | 42 |
| Three consecutive squares | 15 | 73 |

**Programs and inputs**
[`abelian-cube.json`](../../computations/abelian-cube.json) · [`abelian-haar013.json`](../../computations/abelian-haar013.json) · [`abelian-k4.json`](../../computations/abelian-k4.json) · [`abelian-ladder-4.json`](../../computations/abelian-ladder-4.json) · [`abelian-three-squares.json`](../../computations/abelian-three-squares.json) · [`metabelian_haar_quotients.py`](../../computations/metabelian_haar_quotients.py) · [`verify-abelian-quotients.mjs`](../../computations/verify-abelian-quotients.mjs)
