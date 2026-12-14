# Components of cubic vertices, girth and the number of higher-degree vertices

[中文原文](eg64-degree-three-components-girth.zh.md) · [Catalogue](../library.en.md#n108) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

If any finite simple graph has minimum degree at least three and no simple power cycle, take one with the fewest vertices and then the fewest edges, denoted by $G$. Write $n=|V(G)|$, let $h$ count vertices of degree at least four and let $g$ be the girth. Then

$$
                     (5g-3)h\le (g+1)n.
$$

Thus a triangle-free minimum counterexample under this convention satisfies $h\le 3n/11$, with at least $8n/11$ cubic vertices. This improves the triangle-free bound $h\le5n/17$ from [counting high-degree vertices and triangles](eg64-high-vertices-and-packed-triangles.zh.md). At girth at least seven we have $h\le n/4$. The proof also counts short cycles through just one high-degree vertex.

## Every component of cubic vertices has two vertices adjacent to the same high-degree vertex

Let $U$ be the set of high-degree vertices and $S=V(G)\setminus U$. Put

$$
e=\sum_{v\in U}(d_G(v)-4),\qquad k=\#\operatorname{comp}(G[S]),\qquad
\beta=|E(G[S])|-|S|+k.
$$

Here $\beta$ is the cycle rank of the subgraph induced by cubic vertices. Every nonempty proper subgraph has a vertex of degree at most two, or it would itself be a smaller counterexample under the chosen order. In particular, $U$ is independent since an edge between high-degree vertices could be deleted. There are $4h+e$ edges between $U,S$. Counting degrees in $S$ gives

$$
3(n-h)=2(n-h-k+\beta)+4h+e,\qquad
                         n=5h+e-2k+2\beta. \tag{1}
$$

For $h=0$ the girth bound is immediate. Suppose $h>0$. Take any component $D$ of $G[S]$. Deleting $D$ preserves all incident edges at every other cubic vertex and leaves the nonempty set $U$. Thus some $v\in U$ has remaining degree at most two and originally had at least $d_G(v)-2\ge2$ neighbors in $D$. Join two of these distinct neighbors by a simple path in $D$, adding the two edges to $v$ to obtain a simple cycle through this one high-degree vertex, of length at most $|D|+1$. Thus $|D|\ge g-1$. Summing over the components gives $(g-1)k\le n-h$. Substitution in (1) yields the stronger inequality

$$
            (5g-3)h+(g-1)(e+2\beta)\le(g+1)n. \tag{2}
$$

The graph has no 4-cycle, so in the triangle-free case $g\ge5$. The function $(g+1)/(5g-3)$ is decreasing. Substitution of $g=5,7$ gives the two conclusions above.

## Packing short cycles with one high-degree vertex

For an integer $b\ge4$ let $p_b$ be the maximum number of pairwise vertex-disjoint simple cycles of length strictly less than $b$, each containing just one high-degree vertex. For $h>0$ we have

$$
 (5b-3)h+(b-1)(e+2\beta)\le (b+1)n+4\max(0,b-g)p_b. \tag{3}
$$

For each component with $|D|<b-1$ choose one vertex $v$ as in the previous section and construct its short cycle. A high-degree vertex $v$ can be chosen by at most two components. Each takes at least $d_G(v)-2$ distinct neighbors and $d_G(v)\ge4$. Retain just one cycle at each chosen high-degree vertex to get pairwise vertex-disjoint cycles. Hence there are at most $2p_b$ such small components. All components have at least $g-1$ vertices, and each small component falls short of $b-1$ by at most $\max(0,b-g)$ vertices. Thus

$$
              (b-1)k\le n-h+2\max(0,b-g)p_b.
$$

Combining with (1) gives (3). For example in the triangle-free case take $b=6$, so $g\ge5$. Since 4-cycles are also impossible, each witness is a 5-cycle. Hence if $27h>7n$ there are at least $\lceil(27h-7n)/4\rceil$ pairwise vertex-disjoint 5-cycles each with exactly one high-degree vertex. In particular at equality $h=3n/11$ we can take at least $n/11$ such cycles. This allows cut vertices and unbounded maximum degree.

## Attaining the coefficient under finite cycle exclusions

For integers $g\ge3$ and $K\ge g$, there are arbitrarily large connected simple graphs with every degree three or four, a vertex of degree at most two in every nonempty proper subgraph, girth $g$ and

$$
                \frac{h}{n}=\frac{g+1}{5g-3}.
$$

All simple cycles of length at most $K$ are prespecified pairwise vertex-disjoint $g$-cycles. In particular $g=5$ attains $3/11$ while excluding power cycles up to any prescribed finite length. No exclusion of power cycles longer than $K$ is claimed.

**A girth-preserving matching.** Let a simple graph have girth greater than $K$ and bounded maximum degree. Take two lists of $s$ endpoints each with no repetitions within a list but allowing the two lists to intersect. For sufficiently large $s$ one can add $s$ edges according to a bijection between the lists, retaining simplicity and girth greater than $K$. This step increases the maximum degree bound by at most two.

Take a largest partial matching preserving simplicity and girth greater than $K$, treating positions in the lists as the objects to be matched. Bound the size of every radius-$K$ ball in the current graph by $B$, depending only on $K$ and the maximum degree bound after adding the edges. If $a$ is unmatched in the first list, every unmatched vertex of the second list lies within $K$ steps of $a$, or we could add an edge. Thus we already have at least $s-B$ matching edges. Choose any unmatched $b$ in the second list. For $s>5B$ choose a matching edge $xy$ with both ends farther than $K$ from both $a,b$, with $x$ in the first list. Indeed the two balls contain at most $2B$ vertices in total and each meets at most two matching edges. Delete $xy$ and add $ay,xb$. A cycle using just one new edge has length greater than $K$. In a simple cycle using both, the old portions join either $a,x$ and $b,y$ or $a,b$ and $x,y$. In the first case both portions exceed $K$. In the second the $x,y$ portion has length at least $K$ since putting back $xy$ gives an old cycle. This includes $a=b$ with the portion between them of length zero. The new edges are neither loops nor duplicates. Thus the matching gains a pair, a contradiction.

**Skeleton.** Take a sufficiently large multiple $q$ of four and connect a set $X$ of $q$ block vertices by a directed Hamilton cycle. Apply the matching lemma from $X$ to itself to add a set of permutation edges directed from the first list to the second. Compute girth in the underlying undirected skeleton. So far every block vertex has two incoming and two outgoing edges. Divide $X$ into four equal groups. For each $j=1,\ldots,g-3$ add a new set $Y_j$ of $q/4$ vertices and one perfect matching from each group to $Y_j$. Use the lemma at each addition. The maximum degree is always at most $g+1$, so we can fix $q$ sufficiently large in advance to keep the final skeleton simple of girth greater than $K$. There are no $Y_j$ for $g=3$.

**Expansion.** Replace each block vertex $x$ by a private $g$-cycle with a designated vertex $u_x$. Attach both outgoing arcs of $x$ to $u_x$. Attach the two incoming arcs and the $g-3$ edges to sets $Y_j$ to the other $g-1$ cycle vertices, one each. All $u_x$ and all vertices in the $Y_j$ have degree four, and the rest have degree three. Hence $h=(g+1)q/4$ and $n=h+(g-1)q$, giving the claimed ratio. A simple cycle using any edge external to a block projects to a nonempty closed trail in the skeleton with no repeated edge. It contains a simple skeleton cycle, so its length already exceeds $K$.

Finally check the proper-subgraph condition. In any nonempty subgraph of minimum degree at least three, an original degree-three vertex, if present, must have all incident edges present. In each private cycle the $g-1$ cubic vertices form a path and must all be present or all absent. If one path is absent, its $u_x$ loses both cycle neighbors and must also be absent. Move forward one step on the original directed Hamilton cycle of the skeleton. The receiving vertex in the next block loses its neighbor $u_x$, so the next path of cubic vertices is also absent. One full turn would remove all such paths, and the remaining high-degree vertices have no edges among them. This cannot give a nonempty graph of minimum degree at least three. Thus all cubic vertices are present, hence every edge is present since every edge has a cubic end. The chosen subgraph equals the whole graph.

The girth bound and short-cycle packing are necessary conditions on a hypothetical minimum counterexample. Cubic graphs have $h=0$, so these inequalities cannot exclude cubic counterexamples.
