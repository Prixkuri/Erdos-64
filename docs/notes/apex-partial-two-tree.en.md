# A 4- or 8-cycle when deleting one vertex leaves treewidth at most two

[中文原文](apex-partial-two-tree.zh.md) · [Catalogue](../library.en.md#n005) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Partial Lean coverage. Only the identified statements are formalized.

**Theorem.** Let $G$ be a nonempty finite simple graph of minimum degree at least three. If $\operatorname{tw}(G-x)\le2$ for some vertex $x$, then $G$ contains a simple cycle of length four or eight. The bound eight is sharp. The proof below classifies fifteen ordered two-terminal networks by hand. The [Lean end-block theorem](../../lean/Erdos64/ApexLeafBlock.lean#L152) takes a series-parallel presentation as input. Deriving that presentation from treewidth is a written step.

## 1. Retaining an original edge to specify the roots

Suppose there are no 4- or 8-cycles. Write $O=G-x$ and mark the neighbors of $x$. No two **distinct** marked vertices of $O$ can be joined by a simple path of length two or six, since the two edges to $x$ would close a forbidden cycle. Every vertex of $O$ has degree at least two and every degree-two vertex is marked.

Take an end block $B$ of a component of $O$, using the whole component if 2-connected. A bridge end block would have a noncut endpoint of degree one. Thus $B$ is 2-connected with at least three vertices and $\operatorname{tw}(B)\le2$. All degree-two vertices in $B$ are marked except possibly one cut vertex. Choose an original edge $ab$, taking $a$ to be the exceptional vertex if present. Use $a,b$ as ordered roots. Only **internal degree-two vertices** of a network will need marks. We ignore any marks at its roots for now.

The rooted graph $(B,a,b)$ can be built from a single-edge network $E$ by series and parallel operations. Series composition identifies the right root of one network with the left root of the next. Parallel composition identifies corresponding roots. The networks are disjoint before identifications.

Root a tree decomposition of width at most two at a bag containing $a,b$. Repeatedly remove leaf bags contained in their parents. If a nonroot leaf bag remains, choose $w$ in it outside its parent. Only that bag contains $w$, so $w\notin\{a,b\}$ and it has at most two neighbors. If only the root bag remains and the graph has more than two vertices, take the vertex in it other than $a,b$. By 2-connectivity $w$ has exactly two neighbors $p,q$. Suppress $w$ by joining $p,q$ directly, keeping only one $pq$ if already present. This is an edge contraction minor of treewidth at most two retaining the root edge. If more than two vertices remain it is 2-connected. After deleting a vertex other than $p,q$ replace $p,w,q$ in old paths by $pq$. After deleting $p$ or $q$, the vertex $w$ is just a leaf of the old remainder and removing it preserves connectivity.

Repeat until only $ab$ remains. In reverse, replace an edge by two edges in series, or by that path in parallel with the direct edge. Substitute for the corresponding edge in the series-parallel expression. Thus it suffices to treat two-terminal series-parallel networks built from $E$. An internal vertex of any subnetwork in the construction receives no later incident edge, so each internal degree-two vertex has degree two in $B$, differs from both final roots and is marked. Each subnetwork avoids squares, 8-cycles and simple paths of length two or six between distinct internal degree-two vertices.

## 2. Three basic networks and the series rules

Use juxtaposition for series and $\parallel$ for parallel. Define

$$T=E\parallel EE,\qquad D=EE\parallel ETE.$$

Here $T$ is a triangle with a direct root edge. Its third vertex is the tip. The two sides of $D$ are a two-edge path and a triangle extended by one edge at each root. Each of $T,D$ has an internal degree-two vertex adjacent to both roots, respectively the tip and the midpoint of the two-edge path. The tip in $ETE$ gives a second internal degree-two vertex of $D$.

We prove inductively that only the following series words can occur.

| Letters used | Words retained, including both orientations |
|---|---|
| Only $E$ | $E,EE,EEE$ |
| One $T$ | $T,ET,TE,ETE$ |
| Two $T$ | $TET,ETET,TETE,ETETE$ |
| One $D$ | $D,ED,DE,EDE$ |

A single edge qualifies. In a series composition of two classified networks, a junction with $E$ on both sides becomes a marked internal degree-two vertex. The witnesses excluding the following subwords lie within the subword. Their endpoints remain internal degree-two vertices in any longer word containing it.

- In $EEEE$ three consecutive vertices are marked, the first and last two steps apart. In $TEE$ the tip of $T$ and the common endpoint of the two copies of $E$ are two steps apart. For $DEE$ use the midpoint of the two-edge path of $D$. Reversal excludes $EET,EED$ as well.
- Two adjacent letters other than $E$ each have an internal marked neighbor of the shared root, giving a two-edge path between marks. Thus successive occurrences of letters other than $E$ must be separated by exactly one $E$.
- If one is $D$, start at the midpoint of its two-edge path, go to the far root and take the three-step route on the $ETE$ side back to the root at the junction. These four steps followed by the intervening $E$ and one step to a mark of the next letter total six. Thus a word containing $D$ has no other letter except $E$.
- In $TETET$ join the first and third tips through the two copies of $E$ and the two-edge route in the middle $T$, taking $1+1+2+1+1=6$ steps. Without $D$ there are at most two copies of $T$.

These rules leave exactly the fifteen words in the table.

## 3. The parallel rules

For a classified word let $L$ be its root-to-root lengths. Let $I_{\rm l},I_{\rm r}$ be lengths from the corresponding root to an internal mark without visiting the other root. A range $i$–$j$ includes all integers between its endpoints. Reversal swaps the last two columns. Only one orientation of each word is shown.

| Word | $L$ | $I_{\rm l}$ | $I_{\rm r}$ |
|---|---|---|---|
| $E$ | 1 | Empty | Empty |
| $EE$ | 2 | 1 | 1 |
| $EEE$ | 3 | 1–2 | 1–2 |
| $T$ | 1–2 | 1 | 1 |
| $TE$ | 2–3 | 1–2 | 2 |
| $ETE$ | 3–4 | 2–3 | 2–3 |
| $TET$ | 3–5 | 1–4 | 1–4 |
| $TETE$ | 4–6 | 1–5 | 2–5 |
| $ETETE$ | 5–7 | 2–6 | 2–6 |
| $D$ | 2–4 | 1–3 | 1–3 |
| $DE$ | 3–5 | 1–5 | 2–4 |
| $EDE$ | 4–6 | 2–6 | 2–6 |

The columns follow directly from the three letters. Passing through $E,T,D$ takes $\{1\},\{1,2\},\{2,3,4\}$ steps respectively. For a final stop at a mark within a letter, a root of $T$ reaches the tip in one step, or also in two if the other root is allowed. In $D$ without visiting the opposite root, the midpoint takes one step and the tip two or three. If that root is allowed, one can also go three or four steps through $ETE$ and then one step to the midpoint. In pure edge words the internal junctions are marks. These give all entries.

For a parallel combination of $U,V$ apply three tests.

1. A direct root edge on both sides would create parallel edges, contrary to simplicity.
2. If $L_U+L_V$ contains four or eight, the corresponding root paths form a forbidden cycle.
3. At either root, if the sum of the corresponding $I$ sets contains two or six, the two paths meet just at that root and give a forbidden path between marks.

For ease of checking, here are all unordered pairs after the first two tests, identifying simultaneous reversals. The first-column words $TE,TETE,DE$ have the orientations shown. The last column applies the third test. Omitted first entries have no remaining combinations.

| First | Partners after the first two tests | After the third |
|---|---|---|
| $E$ | $EE,TETE,EDE$ | $EE,TETE,EDE$ |
| $EE$ | $EEE,ETE,TET,DE$ | $ETE$ |
| $EEE$ | $EEE,TE,ETE,D$ | $ETE$ |
| $TE$ | $ETE$ | $ETE$ |
| $TETE$ | $ETETE$ | Empty |
| $ETETE$ | $ETETE,EDE$ | Empty |

There remain $E\parallel EE=T$, $EE\parallel ETE=D$ and four more combinations each with a six-edge path between marks.

- In $E\parallel TETE$ go from the first triangle tip via its right corner to the left root in two steps. Use the parallel edge to reach the right root, go back along the final $E$ to the second triangle and reach its tip via the other corner in two more steps. The total is $2+1+1+2=6$.
- In $E\parallel EDE$ go from the triangle tip in $D$ to the left root of $D$ in two steps, along $E$ to the left root of the full network, across the parallel edge to its right root, back along the other $E$ to the right root of $D$, and one step to the midpoint. The total is $2+1+1+1+1=6$.
- In $EEE\parallel ETE$ start at the first internal vertex of $EEE$, take one step to the left root, the four-step route through $ETE$ to the right root and one step to the second internal vertex of $EEE$. This takes $1+4+1=6$ steps.
- In $TE\parallel ETE$ go from the tip in $TE$ via the left and right corners in two steps, along $E$ to the right root, through the other side's $E$ to the next triangle and via its other base corner to its tip. This takes $2+1+1+2=6$ steps.

Each witness has distinct internal degree-two vertices as endpoints. The branch interiors are disjoint and the listed paths simple. Thus parallel composition can produce only $T,D$, already in the list. This completes the induction.

Apply the classification to $(B,a,b)$. Because $ab$ is present, $L$ contains one. Only $E,T$ have this property and $B$ has at least three vertices, so $B=T$. At most one degree-two vertex is unmarked. Two marked corners are joined through the third by a two-edge path, a contradiction. ∎

**Sharpness.** Attach triangular ears along three alternating edges of a hexagon and join a new vertex $x$ to the three tips. The ten-vertex cubic graph becomes outerplanar, hence of treewidth at most two, after deleting $x$. In the remaining graph every cycle except the ears goes around the full hexagon. A square through $x$ would need two ear tips with a common neighbor, impossible since the alternating edges are disjoint. Thus there is no square. Replacing two ear chords on the hexagonal boundary by the two-step routes through their tips gives an 8-cycle. [Outerplanar case and the same sharp example](apex-outerplane-eight.en.md)

For an independent check run the following in the computations directory.

~~~powershell
node verify-treewidth-direct.mjs --fixed-apex
~~~

The program enumerates graphs with boundary along tree decomposition bags always retaining $x$. It tests actual cycles and degrees inside and outside the boundary independently of the series-parallel table. The run gave 28 representative states, 1,349 candidates, largest candidate order 16, 66 production rules and at most six vertices outside the boundary. [Independent checker](../../computations/verify-treewidth-direct.mjs)
