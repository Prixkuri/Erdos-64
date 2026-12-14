# Nilpotent monodromy of class three with distinct matching labels in the abelian quotient

[中文原文](eg64-class-three-distinct-small-abelian.zh.md) · [Catalogue](../library.en.md#n045) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Suppose the three matchings of a finite connected simple cubic bipartite graph have labels $1,a,b$ between the two sides, and the faithful monodromy group $P=\langle a,b\rangle$ has nilpotency class at most three. For a point stabilizer $H$ put $A=P/(H[P,P])$. If the three labels are distinct in $A$, the original graph has a simple cycle of power-of-two length at most $256$. For class three and $|A|>196$ there is already a cycle of length $16$ or $64$. We need only check the integers $n=|A|\le196$ below. For class at most two the bound $16$ applies directly. See the [large abelian quotient theorem](eg64-class-three-large-abelian-handcuff.en.md) and the [class-two monodromy theorem](eg64-class-two-large-abelian-handcuff.en.md).

## The group on an abelian quotient fiber has class at most two

Write $D=[P,P]$, $Z=[P,D]=\gamma_3(P)$ and $K=HD$. Since $P$ has class at most three, $D$ is abelian and $Z$ is central. The subgroup $H'=[H,H]$ is normal in $H$ and contained in $D$, so it is centralized by $D$. Hence $H'\triangleleft K$ with $H'\le H$. Modulo $H'Z$ the image of $H$ is abelian and that of $D$ is central, giving $[K,K]\le H'Z$. In the right action on $H\backslash K$, $H'$ acts trivially and the image of $Z$ is central. Thus the permutation group on this fiber has class at most two.

Suppose the three-matching graph on $A$ has three internally vertex-disjoint paths with common ends of length $D_0$, a power of two at least two. Contract the lifts of each path to a matching between the two endpoint fibers. Use one to identify the fibers. The other two relative to it give closed walks in the base, with permutations in the fiber group above or its conjugate. If two matchings coincide somewhere, the corresponding lifts give a cycle of length $2D_0$. Otherwise each connected component is a simple three-matching graph with monodromy of class at most two and has a power-of-two cycle of length at most $16$. Expansion preserves simplicity since the three base paths have disjoint interiors and lifts of the same path from different fiber points also have disjoint interiors. Thus the original graph has a power-of-two cycle of length at most $16D_0$.

Also project the original graph along the orbits of $Z$ to $Y$. Faithfulness makes the central subgroup $Z$ free on each vertex orbit. It is transitive on each of its fibers, so the original graph is a regular abelian cover of $Y$. The faithful monodromy of $Y$ has class at most two, and distinctness of the three matchings in $A$ ensures simplicity of $Y$. Its abelian orbit quotient is still $A$. After collapsing the $\gamma_3(P)$ fibers, the preimage in $P$ of the basepoint stabilizer is $HZ$, and multiplying by $[P,P]$ gives $HD$. The same three paths in $Y$ also suffice, since lifting to the original graph gives fiber permutations from the abelian deck group. If the monodromy of $Y$ is abelian, $Y$ is the three-label graph on $A$ and its regular abelian covers satisfy the known bound $256$. See [abelian covers of abelian three-label graphs](metabelian-haar.zh.md).

## Two kinds of witnesses for the finite screening

The first witness uses the same 64-step word as in the large quotient proof. Let $W=\mathtt{0120121010210201}$, let $R_i$ be cyclic left shift by $i$ places and put $Q=R_{10}(W)(\mathtt{10})^8\operatorname{rev}(R_2(W))(\mathtt{01})^8$. The program computes the 64 prefix positions in the integer lattice with labels $0,(1,0),(0,1)$, retaining left and right layers. There are 41 distinct layered positions. Try all six permutations of the labels as the origin and the two basis vectors. If one permutation keeps these 41 positions distinct in $A$, the relative-word table of the large quotient proof applies directly. It leaves only two or one types of noncentral collision to avoid, giving a cycle of length $64$ or $16$ respectively. The numerical order threshold is unnecessary here as the embedding needed for the table has been checked point by point in this $A$. See the [64-step word, 23 pairs with equal projection and their collision probabilities](eg64-class-three-large-abelian-handcuff.en.md).

The second witness is three internally disjoint paths of equal length $2,4,8$ or $16$ in an actual finite graph. The program enumerates simple paths along real edges from the left zero vertex, groups them by endpoint and first step, and records their interiors as bit sets. Three pairwise disjoint interiors from three different first-step groups give a witness. Only a bounded number of candidates need be tried per group. All graphs without a witness found go on to the next check.

## Exhausting planar lattices and class-two quotients for all $n\le196$

Normalizing the three labels to the origin and the two planar basis vectors gives $A=\mathbb Z^2/\Lambda$. Enumerate all Hermite bases $(d,0),(r,e)$ with $n=de,\ 0\le r<d$, excluding lattices identifying two of the three labels. The first pass for the remaining $31,127$ lattices gives the following counts.

| Witness in the abelian quotient | Lattices |
|---|---:|
| All 41 layered positions distinct | 29,878 |
| Three equal paths of lengths $2,4,8,16$ | 1, 23, 821, 226 respectively |
| Sent to class-two quotient checks | 178 |

The largest index among these $178$ lattices is $36$. For each remaining lattice enumerate the Heisenberg parameters of a class-two point stabilizer. The central index $m$ divides $n$, and lifts of the two planar basis elements have heights $u,v\bmod m$. The abelian case $m=1$ was settled in the first section. For $m>1$ conjugation transforms the heights to $(u-dj,v+ei-rj)\bmod m$ with $i,j$ running through the residues modulo $m$. One representative per orbit covers every possible $Y$. We use all class-two subgroup parameters, potentially including more graphs than projections of actual class-three graphs. See the [Heisenberg subgroup classification and cover coordinates](eg64-class-two-large-abelian-handcuff.en.md).

Of the resulting $6,165$ labeled conjugacy classes, $2$, $6100$ and $34$ have witnesses with three paths of lengths four, eight and sixteen respectively. The remaining $29$ all have central index two. Of these, $26$ contain the following 16-vertex subgraph. Take four vertex-disjoint squares and choose two opposite vertices per square as ports, joining them by single edges to the preceding and following squares in a ring. The program uses the actual left and right adjacency lists to enumerate each square and opposite pair, joins four squares by single edges and checks disjointness of their vertex sets. Every finite regular abelian cover of this subgraph contains a cycle of length $4,16$ or $32$. Its integer relation-lattice certificate has six states and 46 collision checks. Even when restricting the lifted subgraph to one connected component, the deck group is a subgroup of the original abelian group. See the [four-square ring certificate](../../computations/abelian-four-square-ring.json) and the [sufficiency and verification of relation-lattice certificates](abelian-quotients.en.md).

The last three cases all have $n=4,m=2$ and 16 vertices. In the order $(d,e,r,m,u,v)$ their parameters are $(2,2,1,2,1,0)$, $(4,1,1,2,1,0)$ and $(4,1,2,2,1,0)$. Take the entire $Y$ as the abelian cover base. The three relation-lattice certificates have $17,17,15$ states respectively and 75 collision checks each. All guarantee a cycle of length $4$ or $16$ upstairs. The largest bound comes from three paths of equal length $D_0=16$, so every branch satisfies the asserted bound $256$. See the [first](../../computations/abelian-heis-n4-exception-1.json), [second](../../computations/abelian-heis-n4-exception-2.json) and [third](../../computations/abelian-heis-n4-exception-3.json) certificates.

Run the following commands in the computations directory to verify the actual base graphs and all collision branches of the four certificates respectively. The first command also checks the conjugacy partition, agreement between certificate edge sets and the actual graphs, and exhaustion of the class-two quotients. See the [complete screening script](../../computations/verify_class_three_small_planar.py) and the [class-two coset graph construction](../../computations/verify_heisenberg_small_lattices.py).

~~~text
python verify_class_three_small_planar.py
node verify-abelian-quotients.mjs abelian-four-square-ring.json abelian-heis-n4-exception-1.json abelian-heis-n4-exception-2.json abelian-heis-n4-exception-3.json
~~~

**Programs and inputs**
[`verify-abelian-quotients.mjs`](../../computations/verify-abelian-quotients.mjs)
