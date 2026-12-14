# Parity of marks in a theta with a short arm

[中文原文](eg64-dec10-short-theta.zh.md) · [Catalogue](../library.en.md#n091) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Consider a finite connected simple graph of cycle rank two. Each leaf has both marks $F,D$ and each degree-two vertex has at least one mark. A witness is a power cycle, a simple path of length $2^j-1$ between distinct $F$ vertices ($j\ge1$), or a simple path of length $2^j-2$ between distinct $D$ vertices ($j\ge2$). Take a minimum-order counterexample among such graphs without witnesses. Suppose its 2-core has two poles $u,v$ joined by three internally disjoint paths with arm lengths $a\le b\le c$, where $a\le3$. Simplicity gives $b\ge2$.

**Proposition.** After keeping one original mark at each degree-two vertex and deleting marks at higher degrees, the three arms have the same parity, the graph is bipartite and all $F$ vertices lie on the same side. It follows that a shortest arm of length two is impossible in a minimum counterexample. If its length is one or three then both other arms must be odd and exactly one pole lies on the $F$ side.

**Normalization.** The poles have no attached trees, an ordinary arm vertex has at most one attached tree and each branch vertex has at most two children. Otherwise one can prune an extra branch while preserving the degree conditions, cycle rank and all exclusions. The nine types in the [unicyclic proof](eg64-dec10-two-mark-unicycle.en.md) apply to ordinary arm vertices. Each type gives two sets of actual depths to marks at the site itself or in its attached tree. If an $F$ occurs there, all actual $F$ depths have the same parity and one guaranteed depth has that parity. A word from consecutive ordinary sites on one arm must pass the linear segment test. If an arm has length at least nine, the $F$ marks at all its sites have the same parity measured from a fixed pole, since any seven consecutive ordinary sites align and overlapping successive seven-site words share a non-$T$ site.

## Three length ranges

For $b,c\ge9$, take four ordinary vertices on each long arm from each pole. The four segments are disjoint. There may be an edge between their ends along a long arm, which we omit from the calculation. All guaranteed marks of a four-site word give a two-column distance spectrum from its pole. Each four-site word has an $F$, since three consecutive $T$ sites give a two-step $D$ path. Thus when minimizing word spectra by inclusion we retain the unique parity of root distances to $F$.

Combine the two spectra at a pole, testing sums of lengths to like marks from the two branches through the pole. Group surviving joint spectra by the set of $F$ parities and minimize by inclusion within each group. A record of mixed parity is never replaced by a pure one. Enumerate all assignments at the $a-1$ internal sites of the short arm. Test paths joining the two poles' joint spectra through this arm, as well as paths from these spectra to each internal site of that arm. Actual root paths use distinct arm segments, so ignoring the unchosen middle parts creates no spurious path.

| $a$ | Minimal spectrum combinations with all $F$ aligned | Mixed $F$ parities |
|---:|---:|---:|
| 1 | 90 | 0 |
| 2 | 258 | 0 |
| 3 | 536 | 0 |

Specifically, viewed from $u$, increase the root distances on the $v$ side by $a$ to compare them with the marks on the $u$ side and on the short arm. Each long arm has all its $F$ marks aligned along that arm and an actual $F$ in each four-site segment near its poles. Thus the parity of the long arm is the sum of the two root-distance parities modulo two, precisely the parity of $a$. This proves the proposition in this range.

For $a\le b\le8$ and $c\ge9$ keep both shorter arms in full and four ordinary sites at each end of the third. A mark reached from $u$ along the first arm at depth $i+h$ may also be reached by first following the second arm and then the terminal part of the first, in $b+a-i+h$ steps. The records from $v$ are analogous. Marks of either four-site segment can be joined to any position on the two full arms through its pole. Between the two four-site segments one can use the arm of length $a$ or that of length $b$. The segments do not overlap, and these paths are simple.

First exclude powers of two for $a+b$. Using only the above path-length tests leaves compatible spectra for the following $(a,b)$. This does not assert that the spectra are realizable in full graphs.

| $a$ | Values of $b\le8$ with compatible spectra | Parity of $c$ forced by the $F$ marks at its ends |
|---:|---|---|
| 1 | 5 | Odd |
| 2 | 4, 8 | Even |
| 3 | 3, 7 | Odd |

In each row $a,b,c$ agree in parity and all $F$ marks on the two full arms align with the $F$ marks on the third. The program explicitly compares all three arm parities to avoid inferring bipartiteness incorrectly when some sites have no $F$.

For $c\le8$ construct the entire theta core and enumerate every simple path between any two ordinary sites. Add the guaranteed mark depths at the two ends to the path length to test for forbidden paths. Even-length segment tests can also be made along each such path. An internal pole of the path becomes a degree-two vertex in the cut-out tree. We may supply $F$ to it only when it has the same color as the newly marked $F$ ends. The program uses this exclusion only then. If the arm parities differ, check directly that all nine-type assignments are incompatible. If they agree, try pinning a pair of distinct sites with actual guaranteed $F$ marks of opposite colors, then try to assign the other sites. Infeasibility of the latter test shows that all actual $F$ marks are on the same side. An attached tree in the interior of an arm cannot supply both $F$ parities at a single site. All length cases passed.

This covers all cases with a short arm. The two reductions in the [second part of the long-arm argument](eg64-dec10-two-mark-theta.en.md) now apply unchanged. If both poles are on the $F$ side, remove one arm and supply $F$ at the poles, now of degree two, giving a unicyclic graph without a witness. The added marks cannot create an odd-length $F$ path. If both poles are on the other side, one can prune surplus attached trees at high-degree nonpoles on the $F$ side. Only leaves and degree-two vertices remain there. Deleting the leaves and suppressing the remaining vertices of that side gives a strictly smaller counterexample of cycle rank two. The absence of 4-cycles ensures simplicity after suppression. Therefore the poles lie on opposite sides and all three arms are odd, in particular excluding $a=2$.

## The three-terminal tree in the remaining odd-arm case

Let $A$ be the bipartition class containing the $F$ vertices and let $u\in A,v\in B$ be the poles. Supply $F$ to all of $A$ and remove $D$ from this side except at leaves. By [pruning at nonpoles](eg64-dec10-two-mark-theta.en.md), $u$ is the only vertex of degree greater than two in $A$. Let $x_1,x_2,x_3$ be its three original neighbors. Deleting $u$ turns the core into a tree. Remove the leaves in $A$ and suppress the remaining degree-two vertices of $A$ to edges, producing a tree $T$ on $B$. Each vertex of $B$ has at most one original leaf neighbor since $D$ leaves cannot be two steps apart. Put
$$
F'=B\cap D,\qquad D'=\{b\in B:b\text{ is adjacent to an original leaf}\}.
$$

For each $i$, form $U_i$ from $T$ by adding just one edge joining the **other two** terminals $x_j,x_k$. If that suppressed edge already existed, expanding it and returning via $u$ would give an original 4-cycle. Thus $U_i$ is a simple unicyclic graph. Each edge represents a two-step path in the original graph. The new edge has midpoint $u$, distinct from every other expansion midpoint. Thus every simple path and cycle in $U_i$ expands without repetition. A power cycle or forbidden marked path in $U_i$ would give a witness in the original graph by doubling the length and, for $D'$ ends when needed, appending one original leaf at each end.

Except at $x_i$, the degree in $U_i$ is the original degree minus the number of adjacent original leaves, so the [marking conditions after suppression](eg64-dec10-two-mark-tree.en.md) hold pointwise. The vertex $x_i$ loses one further degree through deletion of $u$. Its marking must be deficient or $U_i$ contradicts the unicyclic theorem. Originally $x_i$ had degree two or three and it has at least one neighbor retained in $T$. Distinguishing whether it has an original leaf neighbor leaves precisely three possibilities.

| $x_i$ in $U_i$ | Mark supplied | Simple path from $x_i$ already present in $U_i$ |
|---|---|---|
| Leaf marked only $F'$ | $D'$ | To another $D'$ vertex, length $2^j-2$, $j\ge2$ |
| Leaf marked only $D'$ | $F'$ | To another $F'$ vertex, length $2^j-1$, $j\ge1$ |
| Unmarked degree-two vertex | $F'$ alone or $D'$ alone | One corresponding path for each mark |

Indeed each addition gives a witness by the unicyclic theorem. There is none from the existing cycle or original pairs of marks, so the new witness must have the new mark as an end. These implications hold separately for all three $U_i$. If $a=1$ the corresponding $x_i=v$ has no attached tree and is unmarked of degree two in $U_i$, forcing both types of path. If $a=3$, the corresponding $x_i$ on the short arm is adjacent to $v$ in $T$. All three $x_i$ were ordinary arm vertices. At most one can have mark $D$ since they are two steps apart through $u$, so at least two originally had attached trees. The three possible virtual edges cannot be freely combined in one lift since any two of them use the same midpoint $u$.

## Verification and scope

Run the [checking program](../../computations/verify_dec10_short_theta.py) as follows.

~~~sh
python -B verify_dec10_short_theta.py
~~~

The exclusions in the tables allow attached trees of arbitrary height. After the necessary seven-site condition determines parity on long segments, the extra path-length tests use just finitely many guaranteed depths. The alignment gives a necessary form for a minimum counterexample. It leaves cases with an odd short arm unresolved.
