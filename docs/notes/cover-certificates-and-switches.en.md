# Contributions of two public projects to Erdős problem 64

[中文原文](cover-certificates-and-switches.zh.md) · [Catalogue](../library.en.md#n016) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Comparison with external results and consequences. External checks are outside the Lean count here.

## Davis's certificate for abelian covers

Davis takes $K_4$ and subdivides edge $01$ as $0,4,1$. Every abelian voltage cover of the resulting five-vertex graph has a simple cycle of length 4, 8, 16 or 32. The version examined is `28c15bae8a86f8ac24b71617b00336849dba04f3`. The author's two Python verifiers passed on all 64 lattices and the sharp 95-vertex example respectively. Converting the certificate to the JavaScript verifier format used here allowed an independent replay of all 546 possible vertex-collision checks, which passed. The author also provides a Lean verification record. The checks described here ran Python and the independent JavaScript program. See the [original argument and two verifiers](https://github.com/1337isnot1337/solved-conjectures/tree/28c15bae8a86f8ac24b71617b00336849dba04f3/results/erdos-gyarfas-abelian-covers).

**Edge $23$ may also be deleted.** The remaining five-vertex graph is $K_{2,3}$, with three paths of length two from 0 to 1. Compressing each complete two-step passage to an edge reduces an abelian cover to two copies of the group $A$ joined according to three fixed increments. If two increments agree, the two corresponding edges expand to a 4-cycle on four distinct vertices. If all three differ, the [coordinate argument for honeycomb graphs](involutions.zh.md) gives a cycle of length 4, 8 or 16. Expanding each edge into two steps gives length 8, 16 or 32. Each internal vertex belongs to just one two-edge path, preserving simplicity. Thus six edges of the original five-vertex seven-edge graph already suffice.

This project also generated a [24-state certificate](../../computations/abelian-k23.json). The independent verifier checks 202 possible vertex collisions. To reproduce it run

~~~powershell
python abelian_quotients.py k23 --max-length 32
node verify-abelian-quotients.mjs abelian-k23.json
~~~

The bound 32 is sharp here too. Delete all lifts of edge $23$ from the author's 95-vertex cover to obtain a cover of $K_{2,3}$. Deleting edges preserves the absence of 4-, 8- and 16-cycles, and the result just proved still guarantees a 32-cycle. The gap for general graphs is that a simple cycle in the cover may repeatedly visit the same base vertex under projection. Thus this does not transfer a simple power cycle back to an arbitrary base.

## Two chapters from Proof Foundry

The version examined is `1f47b1103512ac3ab7af269820f625d81e98e24b`. The project describes its badge as indicating completion of its model review process and lists both chapters as partial results. [First chapter](https://az9713.github.io/proof-foundry/#erdos-gyarfas-cycle-conjecture) · [Second chapter](https://az9713.github.io/proof-foundry/#erdos-gyarfas-deep)

**Independent reroutings on one cycle can be used directly.** On a cycle of length $c$, suppose $r$ distinct edges each admit a detour through a different exterior vertex. Choose any $j$ detours to get a simple cycle of length $c+j$ for $0\le j\le r$. The distinctness of the exterior vertices ensures simplicity. In a graph consisting only of this cycle and the attached triangles, a simple cycle is either a single triangle or goes once around the main cycle. Thus the threshold $r\ge 2^{\lceil\log_2 c\rceil}-c$ is exact for this construction. For $r>0$ the example has degree-two vertices, so sharpness concerns only this rerouting criterion.

Two corrections can be checked directly.

- The triangle bridge lemma in the second chapter needs an exterior path of length at least two, or an explicit exclusion of the edge $xy$ itself. Taking $Q=xy$ just traverses one edge in both directions. A simple graph has no cycle of length two. Proposition 4 that follows already assumes even exterior length at least two and is unaffected.
- The first chapter uses the dodecahedral graph when discussing restrictions on consecutive intervals. Number it as the generalized Petersen graph $G(10,2)$ with outer cycle $0,\ldots,9$, spokes $i(i+10)$ and inner edges joining indices differing by two modulo ten. Independent enumeration gives exactly the lengths $\{5,8,9,10,11,12,13,14,15,16,17,18,20\}$. In particular the interval $[8,16]$ has no gap and $0,1,2,3,4,5,15,17,19,9,8,18,16,14,12,10,0$ is a 16-cycle. The Petersen graph itself still illustrates that reaching a power of two need not require a whole interval of consecutive lengths.

**Absence of 4-cycles gives no general bound on the number of detours on one cycle.** Take a simple cubic graph with a $t$-cycle. Replace each vertex by a triangle, assigning its three incident edges to the three ports. The original $t$-cycle gives a $2t$-cycle with $t$ independent detours. The result is cubic and 4-cycle-free, since a simple cycle passing between triangles visits at least three of them and has length at least six. The parameter $t$ is arbitrarily large. The general difficulty is guaranteeing enough reroutings on a cycle with suitable location and length.

The site also lists as Conjecture C that minimum degree at least three and absence of 4-cycles force a cycle of at least nine edges. Taking the first eight vertices of a longest path gives a finite proof covering arbitrary orders. See the [proof and verification procedure](foundry-circumference.zh.md).

## The role of GitHub samples and the literature

Data in `oaustegard/experiments` at commit `440024a1cf1969c9b245eced4d148e56e8ba821c` label four samples of order 24 and 23 of order 26 as coming from Markström. The two graph6 files were decoded independently, every degree checked to be three and simple paths enumerated from the minimum-labeled vertex of a cycle. All 27 graphs lack 4- and 8-cycles, contain 16-cycles and are Hamiltonian. This verifies only these 27 records. The input SHA-256 digests in order are `595432990810aba675f52554d9757ee75696be4718f547e7d9cfb33855136866` and `fe396d5daa5a092e3932c7ebe7bae3bf4c1e31d8580ed5283b0c94ed30516807`. See the [versioned data](https://github.com/oaustegard/experiments/tree/440024a1cf1969c9b245eced4d148e56e8ba821c/erdos-gyarfas/data).

For minimum order avoiding both 4- and 8-cycles among all graphs of minimum degree at least three, Garcia gives the exact value 24. The paper states that the exclusion through order 23 is supported by DRAT certificates. We use the stated result without a full replay of those proofs here. See [Garcia's paper](https://arxiv.org/abs/2609.04686).

**Programs and inputs**
[`abelian_quotients.py`](../../computations/abelian_quotients.py) · [`verify-abelian-quotients.mjs`](../../computations/verify-abelian-quotients.mjs)
