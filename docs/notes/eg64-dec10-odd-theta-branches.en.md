# Heights of attached trees on a theta with odd arms

[中文原文](eg64-dec10-odd-theta-branches.zh.md) · [Catalogue](../library.en.md#n084) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Use the [reduction for arms of length at least four](eg64-dec10-two-mark-theta.en.md). Among **all** connected finite simple graphs of cycle rank two meeting the marking degree conditions and having no witness, take $G$ of minimum order. Suppose its 2-core is a theta with all three arms of at least four edges. The reduction gives bipartition classes $A,B$ with all $F$ marks in $A$, branch vertices $u\in A$ and $v\in B$, and all arms of odd length at least five. All actual paths are simple. Measure the height of an attached tree from the first vertex off the core, so a single leaf has height zero.

**Conclusion.** At least one attached tree has height at least $32$ and $|V(G)|\ge87$. This is a finite calculation with bounded heights and leaves larger heights unresolved. The following conditions from cutting an arm have no height restriction.

## Terminal paths forced by cutting an arm

Use normalized markings, both marks on leaves, one on degree-two vertices and none elsewhere. The vertices in $A$ carrying $D$ are exactly the original leaves. Indeed the earlier reduction gives an $F$ mark on each ordinary $A$ vertex on an arm. In the attached trees $A$ vertices have even type, whose roots carry $F$, since an odd-type root has a child marked $F$. We may add $F$ to vertices of $A$ below without creating a new odd-length $F,F$ path.

Take any arm and any ordinary $A$ vertex $x$ on it. Delete the edges and interior of the segment from $u$ to $x$ on this arm together with its attached trees, retaining the tail from $x$ to $v$. The other two original arms give the unique cycle. The vertex $u$ becomes degree two, so add $F$. The vertex $x$ becomes a leaf marked $F$, so add $D$. The [unicyclic theorem](eg64-dec10-two-mark-unicycle.en.md) forces an actual path of length $2^j-2$, $j\ge2$, from $x$ to a retained original leaf. The only possible new witness uses the new $D$ mark. Its other end also belongs to $A$ and so must be an original leaf. The initial direction at $x$ is prescribed as well, along the retained tail toward $v$.

Alternatively take any two arms, retain their cycle and all its branches, and delete the open third arm with all its attached trees. Add $F$ at $u$. In this same remainder we obtain both conclusions below.

* Adding $D$ at the degree-two vertex $v$ forces by the unicyclic theorem an actual path of length $2^j-2$ from $v$ to an original $D$ vertex in $B$.
* Leave $v$ unmarked and attach a new leaf carrying both marks. The new leaf lies in $A$, so a new witness must use $D$ between this leaf and an original leaf. Deleting the new leaf edge yields an actual path from $v$ to an original leaf of length $2^k-3$, $k\ge2$.

The exponents need not agree. These conditions specify the actual remainder containing the paths and require no uniqueness of paths between vertices in the original graph.

## Excluding three arms at bounded height

Each internal $A$ vertex on an arm has degree two and mark $F$. Measured from $u$, the ordinary $B$ vertices occur at $1,3,\ldots,2m-1$, with total arm length $2m+1$, $m\ge2$. Each such $B$ vertex is either a degree-two $D$ vertex without an attached tree or has one attached tree whose child root has even type. The former gives depth zero from that $B$ vertex to its recorded $D$ mark. In the latter case record the set of depths of all $D$ vertices in the tree from the $B$ vertex.

To exhaust attached trees of height at most $H$ compute recursively at each exact height the pair of depth sets $(f,d)$ of a rooted tree, the distances from its root to $F,D$ vertices respectively. The root has an external parent edge, so if childless it is a true leaf with record $(\{0\},\{0\})$. For one child shift both child sets by one and add $F$ or $D$ at the root. Retain only choices making no forbidden distance to a descendant of the same type. With two children leave the root unmarked and take the unions of the shifted sets. Exclude any sum of like-type depths across the two sides belonging to the corresponding forbidden set. At exact height $h$ one child has height $h-1$ and the other, if present, has height at most $h-1$. Minimality excludes more children. The unique path between different subtrees passes through the root, so the recurrence exhausts all possibilities. Trees with the same depth sets are interchangeable for further combinations.

Keep only child records with root marked $F$. Adding one to all their $D$ depths gives the possible records at an ordinary $B$ site on an arm, together with $\{0\}$ when no tree is attached. At $H=4$, for instance, the records are exactly $\{0\},\{1\},\{2,3\},\{3,4,5\}$.

Place these records successively along one arm. For sites $i<j$ and entries $p,q$ the actual path length is $p+2(j-i)+q$, tested against the $D$ prohibitions. Extend only surviving words by one record. When the next level has no words, all lengths have been covered. Keep only words of at least two sites as candidates. Arms of lengths $L,M$ together give a cycle of length $L+M$. Also record on each arm the two sets of depths from its known $D$ vertices along the arm to the branch vertices. If two $D$ depths on different arms measured from the same branch vertex sum to a forbidden length, an actual $D,D$ path passes through that vertex. Call unordered arm pairs passing both tests compatible, allowing repetition. The three arms of a real theta must be pairwise compatible. Only some of the actual paths were used, so the exclusions remain valid.

| Maximum tree height $H$ | Most $B$ sites on one arm | Candidate arm words | Compatible unordered pairs | Pairwise compatible unordered triples |
|---:|---:|---:|---:|---:|
| 4 | 7 | 70 | 10 | 0 |
| 6 | 15 | 413 | 106 | 0 |
| 8 | 15 | 433 | 106 | 0 |
| 12 | 15 | 568 | 139 | 0 |
| 14 | 31 | 2,423 | 837 | 0 |
| 20 | 31 | 2,602 | 855 | 0 |
| 30 | 63 | 14,119 | 6,001 | 0 |

The [verification program](../../computations/verify_dec10_theta_shallow_branches.py) generates all arm words, indexes the depths measured from each end and uses set intersections to count all compatible triples. Repeated arms of the same type are included. The last row proves that some attached tree has height above $30$. All descendant leaves of an even-type child root have the same parity as the root, so the height is even and at least $32$.

In the rooted recurrence also keep the minimum number of vertices realizing each pair of depth sets. A leaf costs one and a parent root costs one plus the sum of child costs, minimizing over equal pairs of sets. The calculation gives at least 71 vertices for an admissible rooted tree of height exactly $32$. A taller tree has a descendant tree of height exactly $32$ along a longest root-to-leaf chain, so it also has at least 71 vertices. The 2-core itself has at least $2+3(5-1)=14$ vertices. Each of the other two arms has at least two consecutive ordinary $B$ sites. They are at distance two in the original graph, so both cannot be $D$ vertices without trees. Thus each of those arms contributes at least one more vertex outside the core. The three contributions are disjoint, totaling at least $71+14+2=87$ vertices.
