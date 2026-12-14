# A terminal triangle of a cactus cannot always be replaced by a marked tree branch

[中文原文](eg64-dec10-cactus-terminal-triangle.zh.md) · [Catalogue](../library.en.md#n075) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Take a finite simple cactus with two types of marks $F,D$. Every leaf has both marks and every degree-two vertex has at least one. A witness is a simple power cycle, a simple path of length $2^j-1$ between distinct $F$ vertices for $j\ge1$, or a simple path of length $2^j-2$ between distinct $D$ vertices for $j\ge2$. The local graph below has one external attachment. Count a pending parent edge there for degrees, using only actual local edges to test witnesses.

## Two path spectra of a bare triangle

Let a triangle $cuv$ meet the rest only by the bridge $pc$. After reducing marks, the degree-three vertex $c$ is unmarked and the degree-two vertices $u,v$ each have one mark. If both are marked $F$ they are adjacent, and if both are marked $D$ there is a two-step path via $c$. Hence without a witness assume $u$ is marked $F$ and $v$ is marked $D$. From $c$ into the triangle both types are reached by simple paths of lengths one and two. From $p$ across the parent bridge both spectra are $\{2,3\}$.

No actual marked tree hanging from the same parent bridge $pc$ can be witness-free with both sets of marked depths from $c$ contained in $\{1,2\}$. Otherwise $c$ is unmarked and has a parent edge, so it must have at least two children. All leaves carry both marks, so all descendants have depth at most two. Any nonleaf child's children are all doubly marked leaves and there cannot be two such children since two $D$ leaves would be at distance two. Thus each nonleaf child of $c$ has degree two and is adjacent to a doubly marked leaf. It cannot have mark $F$, so must have mark $D$. Leaf children are also marked $D$, giving a two-step $D$ path between two children of $c$.

## One local environment excludes all tree replacements

At $p$ attach a two-step branch $p-x-y$, marking $x$ only with $D$ and leaf $y$ with both $F,D$. Give $p$ one more external attachment, so it counts as degree three and has no mark. This local graph has just one cycle, a triangle. The simple paths between the distinct $F$ vertices $u,y$ have lengths four and five. Between $D$ vertices, $v,x$ have lengths three and four, $v,y$ have four and five, and $x,y$ have just one step. Hence there is no witness inside the attachment.

**Proposition.** Fix $p,x,y$ and the external attachment at $p$. No actual witness-free marked tree branch can replace the $c$ side while keeping the local graph witness-free. No inclusion of the new branch's two spectra in those of the triangle is required.

**Proof.** Suppose such a tree branch exists and again call its root adjacent to $p$ by the name $c$. Remove redundant marks and keep only two branches at every fork with more than two children. The fork still has degree at least three counting its parent edge. Pruning cannot create a local witness. The [parity induction for marked trees](eg64-dec10-two-mark-tree.en.md) applies to the normalized branch. In that induction the pruning contradictions for one and two children both give complete nontrivial witness-free trees, directly excluded by the tree theorem without assuming anything beyond the attachment.

If $c$ has even type it is marked $F$, and $c,p,x,y$ is a three-step $F$ path. If $c$ has odd type all $F$ vertices of the branch are at odd distance from $c$ and hence even distance from $p$. The only $F$ vertex on the other branch is $y$, also at even distance from $p$. Now remove the external attachment of $p$ and give the newly degree-two $p$ the mark $F$. This is a complete nontrivial marked tree. All distances from the new mark to other $F$ marks are even and the $D$ paths are unchanged, contradicting the tree theorem. ∎

This example rules out tree replacement that keeps the parent bridge and modifies only the triangle side. It is a local graph with one attachment. No completion to a witness-free cactus has been proved.
