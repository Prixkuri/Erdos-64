# Adding a thirteen-vertex piece with one internal bivalent vertex to the four-type gluing theorem

[中文原文](defect-thirteen-ports.zh.md) · [Catalogue](../library.en.md#n022) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let the two-interface piece $Q$ have vertices $0,\ldots,12$ and edges

$$01,02,12,13,24,35,36,45,47,58,67,(6,10),(7,11),(8,9),(8,12),(9,10),(11,12).$$

The two interfaces are $(9,10)$ and $(12,11)$, with the given orders specifying positions 0 and 1 respectively. Vertex 0 remains bivalent inside the piece. Allow $Q$ as an additional choice for a degree-two base vertex in the [four-type gluing theorem](odd-prism-hexagon-theta-gluing.zh.md). The conclusion still holds for arbitrary choices of pieces and interface endpoint pairings. This is a gluing result for a specified piece. Reducing a general failure of hexagon edge coverage to this piece is a separate structural problem.

Fix the two passage endpoints. The simple path lengths avoiding the other endpoint on either interface are as follows.

| Entry position | Exit position | Actual ends | Lengths |
|---|---|---|---|
| 0 | 0 | 9, 12 | 2 |
| 0 | 1 | 9, 11 | 5, 6, 8, 9, 10 |
| 1 | 0 | 10, 12 | 5, 6, 8, 9, 10 |
| 1 | 1 | 10, 11 | 3, 6, 7, 8 |

For instance the two-step path for 00 is $9,8,12$ and the six-step path for 11 is $10,6,3,5,4,7,11$. Thus on a regular segment we may use the same binary change as for the twelve-vertex piece $D$, from two steps in state 00 to six in state 11. This flips both ends and changes the length by two to six after including the corrections on adjacent interfaces.

For a chordless base cycle containing $Q$ but no $P$, take consecutive pieces $Q,X$. Let $R_Y(i,j)$ be the port matrix of piece $Y$, using the matrices for $H,T,D$ from the four-type theorem. For given outer positions $a,b$ and middle interface flip $z$, the available two-piece lengths include

$$p+q+(a\oplus i)+(j\oplus z\oplus k)+(l\oplus b),\qquad p\in R_Q(i,j),\quad q\in R_X(k,l).$$

Charge both outer interface corrections to this segment. Taking the union over route positions, then intersecting over the eight choices of $(a,z,b)$, gives the following full intervals.

| Second piece $X$ | Interval common to all prescriptions |
|---|---|
| H | $[7,14]$ |
| T | $[6,17]$ |
| D | $[8,21]$ |
| Q | $[7,22]$ |
| P, oriented $AB\to cC$ or in reverse | $[7,20]$ or $[6,20]$ |

Reversing traversal gives the whole interval $[8,21]$ for $D,Q$ too. All intervals contain $[8,13]$ as required in the four-type theorem. First check for base cycles through $P$. If present take a shortest such cycle and use the two- and six-step choices for $Q$ in the non-$P$ segment. Otherwise if a cycle visits $D$ or $Q$, take a shortest one among those. It must be chordless, and a pair of consecutive pieces starting at any $D$ or $Q$ supplies $[8,13]$. The remaining nonempty segment still has short and long lengths $L,U$ with $U-2L\ge1$ and individual switches increasing length by at most six. Thus the whole cycle realizes $[8+L,13+U]$, which contains a power of two. Each shared interface correction is used at most once. If no base cycle visits $P,D,Q$, a nontrivial leaf component after bridge deletion contains only $H,T$ and the original balanced-cycle proof applies.

If $Q$ and $X$ share two distinct interfaces, write the two actual pairing flips as $z,w$. Count each interface just once, giving length $p+q+(j\oplus z\oplus k)+(l\oplus w\oplus i)$. For each listed $X$ and every $(z,w)$ the length eight is attainable, including $Q,Q$ and both orientations of $Q,P$. There is no third contact conflict since $Q$ has only two interfaces. If the two interfaces of a single $Q$ may be identified with one another, use the eight-step path of 11 for matching positions and that of 01 for opposite positions. Both avoid the other two ports and become simple 8-cycles after identification.

The [independent finite check](../../computations/verify_defect_thirteen_ports.py) computes the four spectra from the thirteen-vertex edge list and verifies the common intervals for an open pair and the 8-cycles for parallel interfaces. It uses no external graph library.
