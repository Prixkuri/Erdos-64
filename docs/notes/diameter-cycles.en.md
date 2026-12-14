# Power cycles in graphs of small diameter

[中文原文](diameter-cycles.zh.md) · [Catalogue](../library.en.md#n024) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

All graphs in the table are finite, connected and simple with minimum degree at least three. Diameter is the maximum distance between two vertices. Radius is the minimum, over choices of a center, of the maximum distance from that center. Neither order nor maximum degree is bounded. Carr proved that diameter two forces a 4- or 8-cycle. Temeller has also posted a claimed proof for diameter at most three and minimum degree at least four. Our checks include vertices of degree three and are independent of that claim. [Carr's paper](https://arxiv.org/abs/2508.19302) · [Temeller's post](https://github.com/zey9310/zey9310-math/issues/1)

| Hypothesis | At least one of these simple cycle lengths occurs |
|---|---|
| Diameter at most 3 | 4, 8 |
| Radius at most 2 | 4, 8 |
| Diameter at most 4 | 4, 8, 16 |
| Bipartite, diameter at most 5 | 4, 8, 16 |
| Bipartite, diameter at most 4 or radius at most 3 | 4, 8 |
| Bipartite, diameter at most 6 and girth at least 10 | 16 |

## How finite branching handles arbitrary order

Suppose a host satisfies the degree and distance conditions but avoids the specified lengths. A state is a known connected subgraph of that host. Extra host edges between its vertices are allowed. For diameter at most $D$, adding any nontree edge to a breadth-first tree rooted anywhere gives a simple cycle of length at most $2D+1$. Start with a shortest cycle, trying each girth from 3 to $2D+1$ still possible, only even values in the bipartite case. For radius at most two start with an edge incident to a designated center.

At each step pick any unmet condition below.

* If a vertex $v$ of the subgraph has degree below three, some further host edge is incident to $v$. Try every old nonneighbor and one new vertex as its other end.
* If two vertices are too far apart, the host supplies a simple path meeting the distance bound. Each internal vertex may be any old vertex unused on this path or a new vertex. Number new vertices by first occurrence. In a bipartite graph alternate colors. For diameter $D$ it suffices to require distance at most $D-1$ for pairs whose distance has the parity of $D-1$. For the other parity first reach any neighbor of the destination and take the last step.

Reject a branch once it contains a forbidden simple cycle or a cycle shorter than the assumed girth. All its edges would persist in the host. Choosing the constraint with fewest surviving options affects only runtime. Any host could follow at least one branch at every step. Thus a finite search tree with every leaf exhausted rules out all hosts. Resource limits trigger an incomplete report if reached. Every entry in the table closed completely.

Python tests simple paths between the endpoints before adding each edge. JavaScript searches the entire candidate directly, starting each cycle at its least vertex, and removes candidates with identical adjacency lists. In larger checks one may require a shortest completion path in the host. Two old vertices along it cannot be farther apart on the path than their known distance. Among shortest paths, minimize the number of new edges. A subpath between old vertices using any new edge must then be strictly shorter than the known distance. Otherwise replacement shortens the path or preserves its length with fewer new edges. Any repetition after replacement can be removed to shorten it strictly.

| Check | Girth or initial edge | States visited by a complete JavaScript run in the given order |
|---|---|---|
| General, diameter 3 | 3, 5, 6, 7 | 87, 16, 10, 2 |
| General, radius 2 | Any edge at the center | 3,088 |
| General, diameter 4 | 3, 5, 6, 7, 9 | 24,008 / 3,476 / 1,208 / 9 / 3 |
| Bipartite, diameter 5 | 6, 10 | 38, 5 |
| Bipartite, diameter 6 and girth at least 10 | 10, 12 | 37, 5 |

A separate [C++20 program](../../computations/diameter_triangle.cpp) checks the triangle branch for diameter four. It starts with a triangle and one exterior neighbor of each triangle vertex. Minimum degree gives these neighbors and the absence of 4-cycles makes them distinct. The host may contain other edges among these six vertices. C++ and JavaScript visit 20,932 and 24,008 states respectively. The largest retained state has 26 vertices in each implementation. These numbers describe the proof trees. They impose no bound on the host order.

C++ also records the chosen degree or distance constraint at each state and places every state after all its surviving children. In the computations directory run `node verify-diameter-triangle.mjs` to replay the [compressed certificate](../../computations/diameter-four-triangle-proof.txt.gz) with the [independent checker](../../computations/verify-diameter-triangle.mjs). It re-enumerates the edge or path completions of each specified constraint and detects forbidden cycles independently. Across 20,932 states, all 21,781 surviving child checks point to states already proved. Finally the checker tests membership of the initial six-vertex graph. To regenerate the certificate run

```powershell
clang++ -std=c++20 -O3 diameter_triangle.cpp -o diameter-triangle.exe
.\diameter-triangle.exe 4 120 1000000 0 0 triangle-proof.txt
node verify-diameter-triangle.mjs triangle-proof.txt
```

The following commands run in the computations directory. One can first check all starts for diameter four in Node.js, then cross-check with Python or C++. The triangle branch for general diameter four takes longest.

```powershell
python diameter_cycles.py general3
python diameter_cycles.py radius2
python diameter_cycles.py bipartite5
python diameter_cycles.py bipartite6
python diameter_cycles.py general4 5 6 7 9
node verify-diameter.mjs general
node verify-diameter.mjs bipartite
node verify-diameter.mjs radius2
node verify-diameter.mjs general4 3 5 --shortest
node verify-diameter.mjs general4 6 7 9
node verify-diameter.mjs bipartite6 10 12
```

## A cycle length from the radius at maximum odd girth

More generally a graph of minimum degree at least three, radius $r$ and girth $2r+1$ contains a **cycle of length $2r+2$**. This gives the Erdős–Gyárfás conjecture for this class at arbitrarily large radii $r=2^j-1$.

Root a breadth-first tree at a center. Every nontree edge joins two vertices of depth $r$ in different root branches, since otherwise it gives a cycle of length at most $2r$ with the tree path. Each outer vertex has at least two outer neighbors besides its unique parent. Take a simple two-edge path $x,y,z$ in that layer. If $x,z$ were in the same root branch, their tree path would have length at most $2r-2$ and make a cycle shorter than the girth. They are in different branches, so the tree path has length $2r$ and closes the required cycle with $x,y,z$.

## A direct proof for bipartite diameter four

Assume there is no 4-cycle. For vertices $a,b$ at distance four, every $x\in N(a)$ is at distance three from $b$, and conversely. Form an auxiliary bipartite graph between $N(a)$ and $N(b)$, joining $x,y$ if some four-edge geodesic begins with $ax$ and ends with $yb$. There are no isolates. Each side has at least two vertices, so there is a matching of size two, since otherwise all edges would have a common endpoint. Take the two witnessing geodesics. A shared midpoint with $a$ and the two distinct first neighbors would form a 4-cycle. Hence the two paths are internally disjoint and give an 8-cycle.

For diameter at most three any two vertices on one side have a unique common neighbor. Call the two sides points and lines. Choose two lines through a point and two other points on each. No three of the four are collinear. Joining the four in cyclic order gives four distinct lines, hence an 8-cycle in the incidence graph.

For bipartite radius at most three, choose a center $v$. All other points on its side are at distance two and lie on unique lines through $v$, since there are no 4-cycles. Take one such point $a$ and two lines $L,M$ through $a$ missing $v$. On each line at least two points remain besides $a$, on distinct lines through $v$ by the 4-cycle exclusion. Choose $b\in L\setminus\{a\}$ and $c\in M\setminus\{a\}$ with different lines $vb,vc$. The four-edge path $b,L,a,M,c$ and the four-edge path via $v$ form an 8-cycle.

## A direct proof for radius two

Let $r$ be the center and $A,B$ the first and second layers. Suppose neither 4- nor 8-cycles occur. Then $G[A]$ is a matching with possible isolates, and every $b\in B$ has a unique neighbor $p(b)$ in $A$. Thus $B$ is nonempty and $G[B]$ has minimum degree at least two. In $G[B]$ the endpoints of a simple two-edge path must have different $p$-values to avoid a 4-cycle. Those of a simple four-edge path must have equal $p$-values, since otherwise the two distinct parents and $r$ close an 8-cycle.

On a cycle of length at least five in $G[B]$ the parent labels therefore have period four, with labels two positions apart different. The length must be divisible by four, since otherwise repeated cyclic shifts by four connect positions two apart. With lengths four and eight excluded the length is at least twelve. Number cyclically with $p(b_0)\ne p(b_1)$. The edge $b_0b_1$ and the path $b_8b_7b_6b_5$ are disjoint. Joining corresponding ends via $p(b_0)=p(b_8)$ and $p(b_1)=p(b_5)$ gives an 8-cycle. Thus all cycles in $G[B]$ are triangles.

Each triangle is a component. Otherwise let $u,v,w$ span one, take a neighbor $x$ of $u$ outside it and a second neighbor $y$ of $x$ in $B$. If $y$ lies on the triangle we have a 4-cycle. Otherwise $v,w,u,x,y$ and $w,v,u,x,y$ force $p(v)=p(w)$, contradicting the condition on two-edge paths. Every component of $G[B]$ contains a cycle, so this accounts for all components.

The three labels on a triangle are distinct. If two triangles share label $P$, choose a different label $Q$ on the first and $R$ on the second, with $Q\ne R$. Going from $Q$ through an edge of the first triangle to $P$, then through an edge of the second to $R$, takes six steps. Returning via $r$ gives an 8-cycle. Each vertex in $A$ therefore has at most one neighbor in $B$. By minimum degree it has exactly one and also a matching partner in $A$. Labels $P,Q$ of one triangle cannot be matched to each other because that would give a 4-cycle. Their partners both lie outside the three labels. Go from $P$ to $Q$ in four steps through two triangle edges, then return in four steps via their partners and $r$, giving an 8-cycle.

## Bipartite graphs with girth twice the diameter

**Proposition.** A bipartite graph of minimum degree at least three, diameter $d$ and girth $2d$ contains simple cycles of every even length from $2d$ to $4d-2$, hence a power cycle. For diameter six and girth twelve this directly gives a 16-cycle.

Number a $2d$-cycle $0,1,\dots,2d-1$ in order. Vertex $0$ has a neighbor off the cycle since there are no chords. Its distance to $d$ has parity opposite to $d$ and is at most $d-1$. Going from $0$ via this neighbor and then by a shortest path to $d$ gives a new path of length at most $d$. That shortest path cannot pass through $0$, since antipodes on the original cycle are exactly $d$ apart. By girth the new path has length exactly $d$ and avoids the original cycle internally. Indeed, compared with either half of the cycle, the two distinct paths have total length at most $2d$. Any common internal vertex or shorter new path would give a shorter cycle. Call this path $E$. Similarly take a $d$-edge path $F$ from $1$ to $d+1$ internally avoiding the original cycle.

The interiors of $E,F$ are disjoint. A meeting after $i,j$ steps from $0,1$ would let us join the two prefixes by $01$ or the two suffixes by $d(d+1)$. Both closed walks contain cycles, since each uses its original cycle edge just once. The shorter has length at most $\min(i+j+1,2d-i-j+1)\le d+1<2d$, a contradiction.

For $1\le j\le d-1$, take $u$ at distance $d-j$ from $0$ on $E$ and $v$ at distance $j$ from $1$ on $F$. The routes via $01$ and $d(d+1)$ give internally disjoint $u$–$v$ paths of length $d+1$. Diameter and parity give a shortest $u$–$v$ path $P$ of length at most $d-1$. Comparing with both routes, girth forces length $d-1$ and internal avoidance of both routes, hence of $E,F$. Every original cycle vertex $z$ can be reached from $u$ within $d$ steps in the subgraph already built. The two routes through $0$ and $d$ followed by shortest cycle arcs have lengths summing to $2d$. If $P$ met $z$ internally, its prefix to $z$ would have length at most $d-2$ with first edge different from either route via $E$, producing a cycle shorter than $2d$. Thus $P$ misses the original cycle as well.

Go $j$ steps from $u$ along $E$ to $d$, take the longer arc to $1$ of length $d+1$, go $j$ steps on $F$ to $v$ and close by $P$. The length is exactly $2d+2j$. The original cycle gives $j=0$, so the whole even interval occurs. The least power of two at least $2d$ is strictly below $4d$ and belongs to the interval.

**Programs and inputs**
[`diameter_cycles.py`](../../computations/diameter_cycles.py) · [`verify-diameter.mjs`](../../computations/verify-diameter.mjs)
