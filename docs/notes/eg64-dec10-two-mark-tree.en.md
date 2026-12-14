# Distances between two kinds of marks on a tree

[中文原文](eg64-dec10-two-mark-tree.zh.md) · [Catalogue](../library.en.md#n104) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written result. No complete Lean proof is claimed.

**Theorem.** Let $T$ be a finite tree on at least two vertices and $F,D\subseteq V(T)$. Each leaf belongs to $F\cap D$ and each degree-two vertex belongs to $F\cup D$. At least one of the following holds.

* Two distinct $F$ vertices are at distance one or three.
* Two distinct $D$ vertices are at distance $2^j-2$ for some $j\ge2$.

The first alternative uses only the first two distances of the form $2^j-1$, so also implies the version permitting every $j\ge1$. There is no maximum-degree bound. At least two vertices are necessary since the one-vertex tree has no distinct pair.

**Proof.** Suppose a marked tree avoids both kinds of distances and choose such a $T$ with as few vertices as possible. A two-vertex tree has adjacent leaves both marked $F$, so $|V(T)|\ge3$. We first determine the bipartition class containing $F$ and then eliminate that class.

**Determining parity from the leaves inward.** Keep just one existing mark at each degree-two vertex, delete marks at all vertices of degree at least three and retain both marks at leaves. This preserves the degree conditions and cannot create a new forbidden pair. Root the tree at an arbitrary leaf $r$. Each nonroot vertex has at most two children. Otherwise delete one child with all its descendants, leaving the vertex with its parent and at least two children. All other retained degrees and distances among retained vertices are unchanged. This gives a strictly smaller nontrivial counterexample.

For a nonroot vertex $v$, let $T_v$ consist of $v$ and all its descendants. We prove from the bottom upward that every $T_v$ has one of two types.

* In the **even type**, $v\in F$, its degree in $T$ is at most two and each $F$ vertex of $T_v$ is at even distance from $v$.
* In the **odd type**, $v\notin F$, at least one child of $v$ belongs to $F$ and each $F$ vertex of $T_v$ is at odd distance from $v$.

A leaf has even type. If $v$ has just one child $u$, then $v$ has degree two in $T$. If $T_u$ is even, $u\in F$, so the adjacent vertex $v$ cannot have $F$ and $T_v$ is odd. If $T_u$ is odd then all its $F$ vertices are at even distance from $v$. If $v\in D$ retain only $T_v$ and add mark $F$ at $v$. It becomes a leaf with both marks and the other retained degrees are unchanged. The new $F$ is at even distance from all other $F$ marks, and distances between $D$ marks are unchanged. This tree contains the edge $vu$ and is strictly smaller than $T$ since the parent of $v$ was removed, a contradiction. Thus $v$ has only $F$ and $T_v$ is even.

With two children, one subtree cannot be even and the other odd. The even root belongs to $F$ and the odd root has a child in $F$, giving two $F$ vertices three steps apart in $T$. Nor can both subtrees be odd. Otherwise retain only $T_v$ and mark $v$, now of degree two, with $F$. All previous $F$ vertices in the two subtrees are at even distance from $v$ and all other pair distances are unchanged. This tree has at least three vertices and omits the parent of $v$, again contradicting minimality. Thus both child subtrees are even and $T_v$ is odd.

The only child of the root leaf $r$ cannot be even since both ends of the root edge would have $F$. It is odd. The induction also shows that types alternate across every parent-child edge. Hence in the bipartition $V(T)=A\sqcup B$ with $r$ even, each vertex of the even part $A$ is marked $F$ with degree at most two, and the odd part $B$ has no $F$. In particular all leaves are in $A$ and every degree-two vertex of $B$ has $D$.

**Compression to the odd part.** Use $B$ as the vertex set of a new tree $T'$. Each degree-two vertex in $A$ gives a new edge between its two neighbors in $B$. Ignore the leaves of $A$. New edges have distinct ends, and two new edges cannot join the same pair or the original tree would have a 4-cycle. The original path between vertices of $B$ has even length with each internal $A$ vertex of degree two. Thus the new graph is connected and its distances are exactly half the old ones. A cycle of the new graph would expand by replacing each edge with a two-step path through the corresponding $A$ vertex, giving a cycle in the old tree. Hence $T'$ is indeed a simple tree.

Each $b\in B$ is adjacent to at most one original leaf, or two such leaves would both have $D$ and be two steps apart. Let $\ell(b)\in\{0,1\}$ count the original leaves adjacent to $b$. Then
$$
\deg_T(b)=\deg_{T'}(b)+\ell(b).
$$
The set $B$ is nonempty because $r$ has a neighbor. If $B$ were a singleton, its vertex would have degree at most one in $T$, contradicting that all leaves are in $A$. Thus $2\le |B|<|V(T)|$.

In $T'$ put
$$
F'=B\cap D,\qquad D'=\{b\in B:\ell(b)=1\}.
$$
A new leaf $b$ had original degree at least two, so $\ell(b)=1$ and its original degree was exactly two. It originally had $D$ and hence belongs to both $F'$ and $D'$. A new degree-two vertex with no original leaf neighbor originally had degree two and belongs to $F'$. With an original leaf neighbor it belongs to $D'$.

Finally check the forbidden distances. If two $F'$ vertices have distance $2^j-1$ in $T'$ for $j\in\{1,2\}$, they are original $D$ vertices at distance $2(2^j-1)=2^{j+1}-2$ in $T$. If two $D'$ vertices have distance $2^j-2$ in $T'$ for $j\ge2$, their respective original leaf neighbors are distinct and these original $D$ leaves are at distance $2(2^j-2)+2=2^{j+1}-2$ in $T$. Both are forbidden by the original $D$ exclusions. Thus $(T',F',D')$ is a strictly smaller nontrivial counterexample, a contradiction. ∎

## Every $D$ distance is indispensable

For every $j\ge2$ there is a tree satisfying the marking conditions of the theorem in which all $F$ vertices are on the same side and just one distance of the form $2^i-2$ for $i\ge2$ occurs between $D$ vertices, namely $2^j-2$.

Start with a three-vertex path, both leaves marked $F,D$ and the middle vertex marked only $D$. The $F$ vertices are on the same side and the only specified $D$ distance is two. To increase the exponent by one subdivide every old edge once and add a new leaf at each old $D$ vertex. Mark the new tree afresh. Mark subdivision vertices with $F$ and new leaves with both $F,D$. Among old vertices, just the old $F$ vertices receive a new $D$ mark.

Each old leaf gets a new leaf and becomes a degree-two vertex marked $D$. An old degree-two vertex originally marked $D$ gains a neighbor. If originally without $D$, it had $F$ and now has degree two and mark $D$. Other old vertices have degree at least three. All new $F$ vertices belong to the bipartition class opposite the old vertices.

The distance between two new $D$ vertices from old $F$ vertices is twice their old distance, hence divisible by four. From such a vertex to a new leaf the distance is odd. Only pairs of new leaves remain, at distance $2d+2$ where $d$ is the distance between their corresponding old $D$ vertices. For $i\ge3$,
$$
2d+2=2^i-2\quad\Longleftrightarrow\quad d=2^{i-1}-2.
$$
Two distinct new leaves cannot be two steps apart since their old neighbors differ. Thus exactly the specified $D$ distances of the old tree occur in the new tree with each exponent increased by one, completing the induction. ∎

The [example checker](../../computations/verify_dec10_fd_tree.py) computes pairwise distances directly in the generated trees. For exponents two through seven the orders are 3, 8, 20, 49, 119, 288 and the unique specified distances are 2, 6, 14, 30, 62, 126, respectively.
