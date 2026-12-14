# Families of cuts along matched paths and simple power-of-two cycles

[中文原文](eg64-families-of-cuts-along-matched-paths.zh.md) · [Catalogue](../library.en.md#n133) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

In an arbitrary finite simple graph take $n$ pairwise disjoint matching edges and denote the two sets of endpoints by $A,B$, of size $n$ each. Cover $A$ by at most $q$ vertex-disjoint paths and $B$ by vertex-disjoint paths, allowing singletons. Use only vertices on the given side and actual edges of the graph. Given a family of subsets of the matching edges, associate one binary coordinate to each subset. Matched endpoints have identical vectors. For each coordinate independently prescribe that it should stay constant or flip along $B$-edges. On each $A$-path the binary sequence in each coordinate changes at most once. The direction of the change may depend on the path and coordinate.

**Theorem.** Fix $q\ge1,\delta>0,K<\infty$. There exist $\epsilon,a>0$ and $L,N<\infty$ such that for $n\ge N$ the following three conditions guarantee at least $an$ vertex-disjoint simple cycles of one length $P\in\{4,8,16,\ldots\}$, $P\le L$, using only the selected paths and matching edges.

* Some coordinate changes on each of at least $\delta n$ distinct $A$-path edges.
* There are at most $\epsilon n$ paths on side $B$.
* Summed over $B$-edges, the number of coordinates failing their prescribed stay or flip rule is at most $Kn$.

The number of coordinates is unrestricted. The result applies in any parent graph containing this subgraph, with arbitrary unused edges between the paths.

## Comparing two positions along a path

Write $h(x)$ for the binary vector at $x$, $d$ for Hamming distance and $b$ for the fixed flip vector. On one $A$-path, $d(h(x),h(x'))$ is precisely the sum of the numbers of coordinate changes on the edges between $x$ and $x'$, since no coordinate changes twice. Orient each path. Mark the head of each $A$-edge carrying a change, just once even if several coordinates change. Give a $B$-edge $uv$ cost $e(uv)=d(h(u)\mathbin{\oplus} b,h(v))$, where $\oplus$ denotes bitwise addition modulo two. Reading in either direction costs the same. After $k$ steps along $B$, the endpoint vector differs from the starting vector flipped $k$ times by at most the sum of the step costs.

If no uniform constants exist, choose a sequence of violations with $\epsilon=a=1/j, L=N=j$. Keeping just the chosen rail edges and matching edges gives maximum degree three and $o(n)$ path ends on the two sides together. Give each $A$-path a distinct label in $1,\ldots,q$. Take a local limit rooted at a uniform endpoint, retaining rail colors, orientations, path labels, binary marks and the integer costs on $B$-edges. Costs in a fixed radius are tight. For a uniform successor step, $\Pr(e>T)\le K/T$ with undefined steps assigned zero, and similarly in reverse. Rerooting by a fixed word in directed rail and matching steps is a partial injection, and exceptions at path ends have vanishing probability. A union bound over the finitely many words in each fixed radius allows a simultaneous subsequence for all radii. In the limit both colors of rails are doubly infinite paths, and the rail shifts and matching rerooting preserve measure. There is no need to carry the full binary vectors into the limit. If with positive probability the root component contained a finite power-of-two cycle, one could fix a radius and a power length and greedily take linearly many disjoint witnessing balls in the finite graphs, contradicting the choice of violations. [Aldous–Lyons on local limits with a uniform root](https://arxiv.org/abs/math/0603062)

## Connections from long unmarked stretches to positions near marks

Call a limiting $A$-rail active if it contains a mark. Almost surely every active rail has infinitely many marks in both directions. Otherwise there would be a unique leftmost or rightmost mark under a shift-invariant law on the integer line. Summing the equal probabilities that each position is such an endpoint shows that it almost surely does not exist. Intersect over rerooting words to cover the whole root component.

We show that if the partner of a $B$ root lies on an active $A$-rail, so do the partners of its $B$ successor and predecessor. In the finite graphs write $x,y\in A$ for the partners before and after one step. Fix $D,T$ and an integer $R\ge1$. Count only steps with $x$ within distance $D$ of a mark on its path, $y$ at distance greater than $R$ from every mark on its path, and $e\le T$. On a maximal interval of unmarked vertices the vector is constant. Apart from at most $2q$ intervals comprising whole unmarked paths or meeting path ends, any such interval containing an eligible $y$ has at least $R$ vertices. There are at most $n/R+2q$ intervals in all.

Fix one interval and the $A$-path containing $x$. All eligible $x$ have vectors within $T$ of one fixed vector, so the total number of changes between the first and last such $x$ is at most $2T$. This span contains at most $2T$ marks apart from its first vertex. Positions within $D$ of outside marks must be near its ends. Hence there are at most $(2D+1)(2T+1)+2D+2$ eligible $x$. Each gives at most one successor step. Summing over intervals and the $q$ source paths and dividing by $n$ gives the bound

$$
 q\bigl((2D+1)(2T+1)+2D+2\bigr)(1/R+2q/n).
$$

Steps of cost above $T$ have proportion at most $K/T$. These fixed-distance events are visible in finite balls. First pass to the limit along the graph sequence, then let $R\to\infty$, then $T\to\infty$, and finally take the union over $D$. This excludes steps from an active rail to a completely unmarked rail. The reverse argument is identical.

## How many active rails can one partner rail meet?

Start on a $B$-rail meeting an active $A$-rail. All its partners are active by the preceding argument. Take any two positions of the same parity on this rail whose partners $x,x'$ have the same $A$-path label. The cost sum $T$ along this $B$-segment is finite in the limit sample. In the finite graphs the flips cancel after an even number of steps, giving $d(h(x),h(x'))\le T$. Since the $A$-path labels are unique, the actual $A$-path between the partners passes at most $T$ marks, excluding the left endpoint in the original orientation.

Thus $x,x'$ still lie on the same actual $A$-rail in the limit. By activity at $x$, choose $D$ so that walking $D$ steps from $x$ in either direction encounters more than $T$ marks on the traversed edges, allowing two extra marks for endpoint conventions. If no $A$-path of length at most $D$ connected the two positions, this finite-ball condition would contradict the finite graph inequality. Transfer the events for fixed costs, radii and numbers of $B$-steps, then take a countable union. Thus each relevant $B$-rail meets at most $2q$ different $A$-rails, or at most $q$ if all coordinates are prescribed to stay constant.

An actual connected component containing an active $A$-rail consists solely of active rails on side $A$ and the $B$-rails meeting them. The root lies in such a component with probability at least $\delta/2$. After conditioning on this event, rail and matching rerootings still preserve measure. The densities of partner classes exist on both sides. Each $B$-rail has only finitely many partner classes, so the union of those of density zero still has density zero. Average the root indicator along the $B$-rail and take expectations. A uniform $B$ root belongs to this union with probability zero. By the [two-way density theorem](eg64-asymmetric-partner-densities.en.md), in the absence of finite power-of-two cycles the other endpoint of the matching edge almost surely also belongs to a positive-density class. This contradicts the [zero-density partner class proposition](eg64-zero-density-neighbour-rails.zh.md), proving the theorem.

## Geometric form for two matched cycles

Take any family of nonempty proper subsets of the first rail. Suppose at least $\delta n$ distinct edge positions occur as boundaries of chosen sets and successive boundary positions of each individual set are at least $\alpha n$ apart around the circle for fixed $\alpha>0$. Let $r_U$ count the maximal consecutive runs occupied on the second rail by partners of $U$. If

$$
             \sum_U \min\{2r_U,n-2r_U\}\le Kn,
$$

then there are linearly many disjoint cycles of one power-of-two length bounded in terms of $\alpha,\delta,K$ alone. Indeed, cut the first rail into a bounded number of paths of length less than $\alpha n$. Each set changes at most once per path, losing only a bounded number of distinct boundaries. Cut just one edge of the second rail to get a path. In each coordinate choose the stay or flip rule with fewer failing edges. A family of intervals of different lengths and starting positions works directly whenever each length and complementary length is at least $\alpha n$. The intervals need not be translates of one another.

## Short gaps for a positive fraction of translates of one union of intervals

Suppose $W$ on the first rail consists of at most $p$ runs. Let $U$ be a set of selected translations with $|U|\ge\delta n$, and write $r_u$ for the number of partner runs of $u+W$. If

$$
                 \sum_{u\in U}\min(2r_u,n-2r_u)\le Kn
$$

and both $|W|,n-|W|$ are sufficiently large, there are linearly many disjoint cycles of one bounded power length, with constants depending only on $p,\delta,K$. The gap between successive boundaries may be one, and $|W|$ may be $o(n)$. This extends the [result controlling the average over all translates](eg64-low-run-intervals-at-growing-scales.zh.md).

For a proof use all $u\in U$ as vector coordinates on a sequence of violations and choose the flip vector $b$ as above. Partition the coordinates by their stay or flip prescriptions and keep the larger group. Still denoting its translations by $U$, we have $|U|\ge\delta n/2$. Now $b$ is identically zero or identically one. Fix the choice along a subsequence. The expected error count per $B$-step is at most $K$. Coordinate $u$ of the vector at position $x$ on $A$ is $\mathbf1_W(x-u)$.

List the at most $2p$ boundaries of $W$ in circular order. Pass to a subsequence on which their number is fixed and each successive gap is fixed or tends to infinity. Group boundaries across fixed gaps into clusters of width at most some fixed $w$, separated by gaps tending to infinity. Both color classes tend to infinity in size, so each has at least one constant-color gap tending to infinity. In each cluster whose neighboring long gaps have different colors choose a representative position $e$ and record the left-to-right change of color. At least one such cluster exists. With auxiliary edge colors record each translation $z\mapsto z+e$ on $A$ and its inverse to identify actual rails in the limit. These at most $2p$ bijections commute with the $A$ successor. Take a local limit retaining also the binary marks for $U$ and the $B$-edge costs. Forgetting the auxiliary edges gives a local limit of the actual graphs as before.

Say $e$ is available at $x$ if the actual $A$-rail through $x-e=z$ has infinitely many $U$ marks in each direction. This property is invariant along the entire $A$-rail of $x$. A uniform $A$ root has an available $e$ with probability at least $\delta/2$, since a fixed translation sends a uniform root to a uniform root and a rail containing a $U$ mark almost surely has two-sided recurrence. From the partner of $x$ take any fixed number of $B$-steps and let $y$ be the $A$ partner of the endpoint. The cumulative cost $T$ is typically finite. In the finite graphs compare $\mathbf1_W(y-u)$ with $\mathbf1_W(x-u)$ coordinate by coordinate. Under a common rule of preserving or reversing color there are at most $T$ errors at marks $u$.

Choose a finite radius $D$ on either side of $z$ so that there are more than $T+w+2$ marks of $U$ in each of the relative ranges $[-D,-w-2]$ and $[w+2,D]$. For these $u$, the points $x-u=e+(z-u)$ fall on opposite sides of the chosen cluster, giving two opposite constant colors. Consider the window of $2D+1$ positions containing $y-u=(y-z)+(z-u)$. Eventually it meets at most one cluster. Replace the interior of that cluster by a single change between its outside colors, or a constant if the colors agree. This alters at most $w+1$ positions. If there were no net change in the required direction, the simplified word would be constant or would change only in the opposite direction. It could not contain a correctly colored mark in each of the two ordered groups. Hence the original word would also have more than $T$ errors. Thus the window meets a cluster with the correct net direction, whose representative $f$ is within $D+w+1$ steps of $y-z$. If the window meets just one end of the cluster, simplify the entire cluster first and then restrict to the window.

This finite-window argument shows that in the limit $y-f$ and $z$ belong to the same actual $A$-rail. In particular $f$ is available at $y$. More precisely, for fixed $T,D$ and number of $B$-steps the conclusion in the finite graphs is that some representative label $f$ allows a walk from $y-f$ to $z$ in at most $D+w+1$ actual rail steps. This is a bounded-ball event with the translation labels added. Take a countable union over the allowed finite parameters.

For fixed $x$ and available representative $e$, use the rail of $x-e$ as a reference. All partners of **the same** $B$-rail lie in translates of this reference rail by at most $2p$ representatives, and every $A$-rail encountered has an available representative of its own. These $A$-rails and their neighboring $B$-rails form a union of components of positive probability closed under actual edges. Condition on the root lying there, forget the translation edges, and apply the two-way density and zero-density propositions as before for the claimed finite packing. No auxiliary edge is ever used in a power-of-two cycle.
