# Odd terminal blocks in a cactus

[中文原文](eg64-dec10-decorated-odd-terminal-cycles.zh.md) · [Catalogue](../library.en.md#n077) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Use the degree conditions of the [marked tree theorem](eg64-dec10-two-mark-tree.en.md). Leaves carry both $F,D$ and degree-two vertices at least one mark. A witness is a simple power cycle, a simple path of length $2^j-1$ between distinct $F$ vertices for $j\ge1$, or a simple path of length $2^j-2$ between distinct $D$ vertices for $j\ge2$.

Suppose a cycle $C$ of the cactus has a designated attachment $r\in C$. At every cycle vertex except $r$ all outside branches are trees, and the rest of the graph containing cycles is accessible only through $r$. Call $C$ a terminal block. We derive necessary conditions in the absence of a witness. Discard any irrelevant marks on high-degree vertices. If an ordinary cycle vertex has several trees, retain just one. Its degree stays at least three. Ignore trees and marks at the attachment itself in the tests.

**Theorem.** An odd terminal block has length three or five. On a bridge path from its attachment with only tree branches off its internal vertices, a terminal triangle cannot be followed by four consecutive such ordinary vertices, and a terminal pentagon cannot be followed by even one. In particular every finite connected cactus with exactly two cycles of which at least one is odd has a witness. Arbitrary trees may attach to the cycles and between them, and the cycles may share a cut vertex.

## Path lengths of the terminal block

Use the nine types of ordinary vertices in the [unicyclic proof](eg64-dec10-two-mark-unicycle.en.md). They apply also to ordinary interior vertices of the bridge path, since after removing excess branches each vertex has two main path edges and at most one attached tree. Each type records sets $F_i,D_i$ of actual marked depths reachable from that vertex into its tree or at the vertex itself. For deep branches use only the finitely many guaranteed depths in the table.

Write $n=|C|$. Number the cycle vertices other than $r$ from $1$ to $n-1$ in one direction starting at $r$. These $n-1$ ordinary vertices must first pass the linear word test in the unicyclic proof, which checks short marked paths and segments that can be cut out as independent marked trees. It uses only the long arc avoiding $r$. For each $i<j$ one may also take the other arc through $r$, giving length $a+(n-j+i)+b$ for depths $a,b$ at the two sites. Attachments at distinct sites are disjoint, so the path is simple. The program tests this second arc against forbidden lengths $1,3,7,15,31$ for $F$ and $2,6,14,30$ for $D$.

From the attachment each depth $a$ at position $i$ gives both $a+i$ and $a+n-i$. Combine these separately for $F,D$ into two sets at the attachment. Further exclusions persist on adding more actual path lengths, so we need only the spectra minimal under inclusion in both sets.

| Cycle length | Surviving oriented words | Distinct spectra | Minimal spectra |
|---:|---:|---:|---:|
| 3 | 10 | 5 | 3 |
| 5 | 2 | 1 | 1 |
| 7 | 0 | 0 | 0 |

**Excluding all odd lengths above seven.** If $n\ge9$ is odd, in every seven-vertex window of the ordinary arc all $F$ marks have the same parity relative to linear numbering. This is the seven-site table of the unicyclic proof. Consecutive windows share six vertices, necessarily with an $F$ record since three consecutive ordinary sites with only $D$ give a two-step $D$ path. Thus the $F$ parity is consistent throughout the arc. Starting at $r$ take four ordinary sites outward on the left and four on the right. The two sets are disjoint. Measuring the $F$ lengths supplied by the two sets from $r$ gives opposite parities on the two sides, since the two root distances of a cycle site sum to the odd length $n$.

Enumerate four-site words on the nine types, keeping those passing the linear test with common $F$ parity relative to the numbering. At site $i$ record $i+F_i$ and $i+D_i$ for $1\le i\le4$. Each retained word has an $F$ record. There are 17 minimal spectra for even root distance and 22 for odd. For an even and an odd spectrum the left and right marks may be joined through $r$ with length the sum of their root distances. All $17\cdot22$ pairs of minimal spectra give a specified forbidden length, excluding $n\ge9$. No upper bound on cycle length is used.

## The bridge path beyond the attachment

Starting from the odd terminal attachment $r$, consider ordinary bridge path sites at distances $d=1,2,\ldots$ in order. Append each of the nine possible types for the new site to the current word. Check the ordinary word and each sum of matching types of lengths supplied by the terminal block and the new site plus $d$. The table gives all minimal spectra and the number of surviving words at each step.

| Terminal block | $F$ lengths from $r$ | $D$ lengths from $r$ | 1 ordinary site | 2 sites | 3 sites | 4 sites |
|---|---|---|---:|---:|---:|---:|
| Triangle | 1,2 | 1,2 | 1 | 1 | 1 | 0 |
| Triangle | 2,3,4 | 2,3,4 | 1 | 1 | 0 | 0 |
| Triangle | 3,4,5,6,7,8 | 1,2 | 0 | 0 | 0 | 0 |
| Pentagon | 2,3,5 | 1,2,3,4,5 | 0 | 0 | 0 | 0 |

If the other end is also an odd terminal block, let its attachment be at distance $s$ from $r$. When they coincide, $s=0$ and lengths add directly. Both marked endpoints lie off their own attachment and the path through the common vertex is still simple. When the attachments differ the table gives $1\le s\le4$. For each remaining word of $s-1$ sites use each of the four minimal spectra as the far end. Test marked paths of the same type between attachments and from the second attachment to every ordinary site. All combinations fail. In a cactus with exactly two cycles the cycles meet at one vertex or are joined by a unique bridge path, with all other branches trees. This excludes the case of two odd cycles.

## An even cycle at the other end

Combine an odd terminal block with at most three ordinary bridge sites to form one side. Viewed from the other attachment, add the attachment distance $s$ to the odd block root distances and $s-i$ to the records of intermediate site $i$. If the attachments coincide keep the original records. The four minimal terminal spectra with all surviving ordinary words above give ten minimal outside spectra. Every path realizing such a length stays outside the even cycle and its attached trees except at the terminal attachment.

Even lengths four, eight and sixteen already give witnesses. For lengths six, ten, twelve and fourteen the two-arc test gives 216, 2,030, 7,101 and 8,284 oriented words respectively, with 6, 11, 15 and 11 minimal spectra under inclusion. Every combination of a minimal even cycle spectrum with any of the ten outside spectra gives a forbidden path at the attachment.

For the remaining even lengths $n\ge18$, take eight ordinary sites on either side of the attachment. These two segments are disjoint and all $F$ root distances on them have the same parity. As before, seven-site windows overlap along the long arc after removing the attachment, and $n$ is even. Among the aligned eight-site words passing the linear test there are 39 minimal spectra of even root distance and 38 of odd root distance. Take left and right minimal spectra in the same parity class and any outside spectrum. Checking sums of like-type lengths for all three pairs of groups leaves no combination for either parity. The groups use paths disjoint except at the attachment. This completes the two-cycle case with at least one odd cycle and proves the theorem.

**Corollary.** Every nontrivial finite connected marked cactus with at most two cycles has a witness. If such a counterexample exists, minimize first the number of cycles and then the order. The pruning, subgraph and bipartite compression operations of the [minimum counterexample reduction for cacti](eg64-dec10-two-mark-cactus.en.md) preserve the bound of two cycles. Thus its proof still forces a triangle or pentagon in this subclass. The tree and unicyclic theorems already exclude zero and one cycle. Hence the minimum counterexample has exactly two cycles with at least one odd, a contradiction.
The [checking program](../../computations/verify_dec10_terminal_odd_cactus.py) uses the [nine unicyclic types and linear word test](../../computations/verify_dec10_two_mark_unicycle.py). Reproduce with

~~~sh
python -B verify_dec10_two_mark_unicycle.py
python -B verify_dec10_terminal_odd_cactus.py
~~~

The tables give exclusions proving that some witness must exist. A word passing part of the local tests need not be realizable by a full graph. More generally, the [bare triangle example](eg64-dec10-cactus-terminal-triangle.en.md) shows that closing off a bridge path does not imply that an individual terminal block can be replaced by an actual marked tree.
