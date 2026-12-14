# §§6.79–6.88 · Adjustable cycles and two-terminal networks

[中文](networks.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§6.67–6.78](degrees.en.md) · [§§6.89–6.94 →](latest.en.md)

> New results here have written or computational evidence. No end-to-end Lean verification is claimed.

<a id="sec-6-79"></a>

## 6.79. Seven adjustable base cycles built from two-terminal pieces

Give the edges of $K_4$ positive weights with minimum $t$. Among the four triangles and three quadrilaterals there is a cycle whose weight differs from every power of two by at least $t/2$. The constant is best possible. Suppose each base cycle of weight $L$ realizes every integer length in $[L+E,2L-E]$, with $E\ge1$, and the six minimum branch weights are all at least $3E/2$. Then some expansion gives a simple power cycle. Consequently the following simple base graphs in a general minimum-order counterexample have treewidth bounded in terms of $s$ alone. Each edge represents a network on at most $s$ vertices, meeting other networks only at the indicated common endpoints. After optionally removing one leaf terminal and advancing it by one step, the terminals have degree at least two, internal vertices degree at least three, and adding the terminal edge gives a 2-connected graph. [Weights, intervals and treewidth](../notes/eg64-stretching-the-seven-cycles-of-k4.zh.md)

If the largest weight is at most $R$ times the smallest, replace each interval $[L,2L]$ by $[L,(2-1/(R+1))L]$. Their union still meets a power of two. For $1\le R\le2$ the optimal stretch factor is exactly $\max(3/2,(2R+1)/3)$. All parameters for equality in the general upper bound have been determined. [Multiplicative bound and sharp examples](../notes/eg64-multiplicative-gaps-in-the-seven-k4-cycles.zh.md)

<a id="sec-6-80"></a>

## 6.80. Path lengths between arbitrary vertices and both parities across two shores

In a sufficiently large minimum-order counterexample on $n$ vertices, any two distinct vertices are joined by simple paths of at least $\Omega(\sqrt{\log^{(4)}n/\log^{(5)}n})$ different lengths, where $\log^{(j)}$ denotes the $j$-fold iterated binary logarithm. Cut vertices are allowed. In a 2-connected graph of this kind, take any separating pair. Closing paths in its largest shore and any other specified shore gives this many distinct lengths for each of odd and even cycles. Apply SPQR decomposition to the block containing the terminal paths after adding a reference edge. Order reductions use only actual subnetworks. [Two vertices and two shores](../notes/eg64-path-lengths-at-any-two-vertices.zh.md)

In a 3-connected minimum-order counterexample put one endpoint in a 2-connected nonbipartite induced subgraph. Suppose the other lies in an outside component $D$ with only a bounded number of vertices adjacent to the subgraph. For large $|D|$ each parity occurs at $\Omega(\sqrt{\log^{(3)}|D|/\log^{(4)}|D|})$ distinct path lengths. This includes arbitrary endpoints on opposite shores of a cyclic 3-edge cut. A family of 3-connected weighted wheels shows that even with unboundedly many lengths in a weighted skeleton, one parity can have just one length. [Parity and weighted wheels](../notes/eg64-parities-of-paths-from-an-odd-subgraph.zh.md)

<a id="sec-6-81"></a>

## 6.81. Simple even cycles near power lengths in a minimum counterexample

Given maximum degree bound $D$ and an integer $R\ge8$, a minimum-order counterexample with $n$ vertices has at least $c(D,R)n$ distinct simple even cycles. Each length $L$ exceeds the largest power below it by at least two and at most $\max(4,4L/R)$. This includes the cubic case. Different cycles can have equal lengths. Remove adjacent pairs of cubic vertices simultaneously and take a power cycle in a smaller graph retaining minimum degree at least three. Separately, at arbitrary maximum degree, to each of $m$ specified disjoint triangles one can assign an odd and an even cycle of consecutive lengths. The pair differs by one step inside the assigned triangle and all $2m$ cycles are distinct. [Reduction, grid covering and triangle assignments](../notes/eg64-even-cycles-from-paired-degree-three-vertices.zh.md)

<a id="sec-6-82"></a>

## 6.82. A twelve-edge path and stretching the seven cycles

Let a finite simple network have distinct terminals of degree at least two, other vertices of degree at least three, and be 2-connected after adding the terminal edge. If there are no 4-, 8- or 16-cycles, a simple terminal path has length at least twelve, regardless of order and maximum degree. Two exhaustive searches start with a putative longest terminal path and add ears. At all eleven initial lengths the degree requirements prevent completion. Under the comparison assumptions for the networks of §6.79, now allowing one leaf edge to be removed at each end, this raises the ratio of longest to shortest path length to at least $15/8$. For branch weight ratio $R<7$ there is an explicit threshold and for $R=7$ a finite threshold for obtaining a power cycle, subject to the stated number of networks on each base cycle. See §6.88 for the later improvement. [Ear search and branch thresholds](../notes/eg64-long-terminal-paths-in-two-ended-networks.zh.md)

<a id="sec-6-83"></a>

## 6.83. Edges between original singletons after triangle contractions

In a general minimum-order counterexample repeatedly contract triangles consisting of three cubic vertices. Let $J$ be induced by the final vertices still representing single original vertices. In any partition of $V(J)$ into cliques there are at least three interclique edges. Consequently $J$ has at least four edges, and if there are exactly four they form a single star. Replace the original pieces of orders three, seven and fifteen by smaller ones, then contract cliques. Removing an interclique edge can leave one vertex of degree two. Global port counts ensure that even gluing two copies at that vertex gives smaller total order. A power cycle in the smaller graph stays in one copy and lifts through the original pieces to a simple cycle of twice the length. In the remaining four-edge star each leaf is cubic in the original graph, and any two specified leaves give two kinds of restrictions on external path lengths. [Cliques, gluing and the four-edge star](../notes/eg64-cliques-of-singletons-in-three-port-contractions.en.md)

<a id="sec-6-84"></a>

## 6.84. Shallow minors and separators for adjustable pieces

Let each base vertex represent a connected piece of order at most $W$. Suppose in every sufficiently long simple base cycle at least an $\eta$ fraction of the turns permit two actual terminal paths differing in length by one or two. If the expansion contains no power cycle, then with $W,\eta$ and the length threshold fixed, each simple depth-$r$ minor of the base has average degree at most $(\log(2+r))^{2+o(1)}$. Every $N$-vertex subgraph has treewidth and a $2/3$-balanced separator of size at most $\sqrt N(\log(2+N))^{3/2+o(1)}$. The same holds for bounded two-terminal networks placed independently along edges with the corresponding edge condition. A balanced subdivision theorem supplies enough branch vertices. A monochromatic tight cycle then brings the sum of turn midpoints close to the target power while preserving simplicity and even parity of a reference expansion. For fixed hypercycle lengths, prescribed even cycles in bipartite graphs give an independent weaker proof. [Turns and two tight-cycle arguments](../notes/eg64-shallow-minors-and-adjustable-turns.zh.md) · [Kim and coauthors on balanced subdivisions](https://arxiv.org/html/2401.15403v2#S1.SS1) · [Sudakov–Tomon on prescribed tight cycles](https://people.math.ethz.ch/~sudakovb/tight-hypergraph-cycles.pdf#page=20)

For the two-terminal networks of §§6.79–6.82 a further direct argument allows one leaf edge removed at each end of every network. Put the actual minimum lengths of all six branches in $[X,2X]$ with $X$ large enough for the seven-cycle criterion. Applying it in the original graph gives a power cycle. This yields a polylogarithmic bound on shallow minor density with no assumption on the weight ratio across the entire base. [Six branches and connections in the branch trees](../notes/eg64-polylogarithmic-shallow-cliques-in-adjustable-networks.zh.md)

<a id="sec-6-85"></a>

## 6.85. Large treewidth forces paths of original singletons

Fix $\gamma>0$. In any sufficiently large counterexample of order $n$ with $\operatorname{tw}(G)\ge\gamma n$, for each fixed $0<\beta<1/8$ there are at least $\gamma n/(2\lfloor n^\beta\rfloor)$ disjoint paths on $\lfloor n^\beta\rfloor$ vertices consisting entirely of original singletons in the canonical partition. If all singleton paths have at most $\ell$ vertices, every base cycle longer than $\ell$ contains a fraction at least $1/(1+\ell)$ of nonsingletons. Their turn spectra are full integer intervals. Track the dependence on $\ell$ in §6.84 and remove a maximal packing of paths. The remaining treewidth is $o(n)$. This permits the case where all vertices are singletons. [Quantitative treewidth and disjoint paths](../notes/eg64-treewidth-and-paths-outside-contracted-triangles.zh.md)

<a id="sec-6-86"></a>

## 6.86. Decomposition and path spectra of critical two-terminal networks

Suppose the minimum counterexample order $n$ satisfies $n>(2m+4)m$. Take a power-cycle-free network of order at most $m$ with distinct terminals of degree at least two, internal degrees at least three and 2-connectivity after adding the terminal edge. Write $a,b$ for the shortest and longest simple terminal path lengths. In the critical case $b=2a+1$ every nonbridge block attains equality and consecutive nonbridge blocks are separated by exactly one bridge. If a 2-connected critical block splits after deleting both roots, then $a$ is a power of two and removing the two terminal edges of one shore gives a smaller critical network of terminal distance $a-1$. With §6.82 this gives $a\ge6$, and $a\ge8$ in the split case. These are intermediate restrictions refined below. Separately, join copies of one network in a ring by choosing at each junction whether to add an edge or identify vertices. Additive semigroups at both ends of the length spectrum and residues of powers of two give a necessary and sufficient condition for this construction to yield infinitely many counterexamples. No network meeting it is known here. [Equality and block decomposition](../notes/eg64-critical-two-terminal-networks.en.md) · [Ring construction and semigroup criterion](../notes/eg64-fringes-of-a-critical-two-terminal-network.zh.md)

<a id="sec-6-87"></a>

## 6.87. Cycles of length four or eight after an edge deletion at small diameter

Let a connected simple graph have at least three vertices, with only two specified vertices possibly of degree below three. If adding the edge between them gives diameter at most three or radius at most two, the original graph contains a 4- or 8-cycle. Roots may be leaves and the edge may already exist. In particular, in a graph of diameter at most three and minimum degree at least three, such a cycle survives deletion of any one specified edge. The triangular prism shows the failure for two arbitrary independent edges. In a 2-connected graph of diameter at most four and minimum degree at least three, if a separating pair has $r$ shores, at least $r-1$ shores each have a 4- or 8-cycle avoiding the root edge. Thus a connected graph of diameter at most four and minimum degree at least three with neither cycle is 3-connected. Two programs checked each finite extension argument. [Diameter three and edge deletion](../notes/eg64-dec10-compact-shore.en.md) · [Radius two and separating pairs](../notes/eg64-dec10-radius2-shortcut.en.md)

There is also a sparser two-center class. Take disjoint depth-two trees, each root having at least two children and each child two leaves. Add any 2-factor on all leaves. There is a cycle of length 4, 8 or 16. The leaves may be distributed over many cycles. Combinatorial arguments reduce the outstanding cases to at most 32 leaves and two different checks finish the proof. [Arbitrary leaf 2-factor](../notes/eg64-dec10-two-trees-leaf-cycles.en.md)

<a id="sec-6-88"></a>

## 6.88. Critical parallel networks and prescribed first and last edges

Under the minimum-order comparison of §6.86 a 2-connected critical block remains connected after deleting the roots. If there were two shores, equality would force a path of length $2a+1$ in each. A power cycle obtained after adding the root edge leaves a path of length $2a-1$ in one shore. Together with the other shore this gives a $4a$-cycle, a contradiction since $a$ is a power of two. The case of a connected remainder has not been excluded. For a bipartite remainder one can prescribe the first and last edges simultaneously within the corresponding parity classes. A further finite ear search, with no bound on network order, improves the path length lower bound of §6.82 from twelve to sixteen. [Parallel case](../notes/eg64-dec10-terminal.en.md) · [Four ports and path pairs](../notes/eg64-dec10-four-terminal-paths.en.md) · [Ear counts and comparison with public results](../notes/eg64-dec10-external.en.md)
