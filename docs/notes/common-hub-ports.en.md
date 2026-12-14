# A path criterion for attaching several bivalent ports to one hub

[中文原文](common-hub-ports.zh.md) · [Catalogue](../library.en.md#n013) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $H$ be a connected simple graph whose degree-two vertices are exactly $T=\{u_1,\ldots,u_k\}$, $k\ge3$, with all other degrees at least three. Assume pairwise port distances at least three and no simple power cycle in $H$. Choose an offset $e_i\in\{0,1\}$ at each port. Identify all ports with $e_i=0$ as $z$ (add a new vertex $z$ if there are none) and join $z$ to each port with $e_i=1$ by one edge. The graph is connected and simple. The distances prevent loops and multiple edges upon identification and prevent the new edges from duplicating old ones. Each unidentified port now has degree three, original nonports keep their degrees, and $z$ has degree $2|\{i:e_i=0\}|+|\{i:e_i=1\}|\ge3$.

**Exact criterion.** The resulting graph is a counterexample to the Erdős–Gyárfás conjecture if and only if for each distinct pair $u_i,u_j$ every simple $u_i,u_j$ path $P$ internally avoiding all zero-offset ports satisfies

$$ |E(P)|+e_i+e_j\ne 2^s\qquad(s\ge2). $$

Simple cycles avoiding $z$ come from the original graph. For one through $z$, the two incident edges determine the original ports used. If both belong to the same zero-offset port, the cycle is again original. If the ports are different, split $z$ at these two ends and delete any extra edges from positive offsets. This leaves the required simple path internally avoiding zero-offset ports. Conversely closing such a path gives a simple cycle with length increased by exactly $e_i+e_j$. For 2-connectivity of the result it suffices that $H$ is 2-connected and remains connected after deletion of all zero-offset ports. Deleting $z$ gives this remainder. For another single deletion use 2-connectivity of $H$, with enough connections remaining to $z$ (when all offsets are positive we have $k\ge3$).

**A sufficient test using only pairwise length spectra.** Constrain the offsets using all simple paths between each pair of ports. This gives a 2-SAT instance. A path of length $2^s$ forbids both offsets being zero. A path of length $2^s-1$ requires equal offsets. A path of length $2^s-2$ forbids both being one. Any satisfying assignment gives a counterexample. Thus if the conjecture holds, the binary constraints for every eligible $H$ must be unsatisfiable. Unsatisfiability rules out only this sufficient test. The exact criterion may still ignore paths through interior zero-offset ports.

**Four bipartite ports.** Denote the black ports by $a,b$ and the white ones by $c,d$. If the conjecture holds, all three conditions below are necessary.

1. There is a simple path of length $2^s$ between $a,b$ or between $c,d$. Otherwise take all offsets zero.
2. There is a simple path of length $2^s-2$ between $a,b$ or between $c,d$. Otherwise take all offsets one.
3. Mark black–white pairs having a path of length $2^s-1$. At least two marked pairs share an end. Indeed, if neither $ac$ nor $bd$ is marked, set $e_a=e_d=0$, $e_b=e_c=1$. Only $ac,bd$ can now produce new even cycles, and either would require a marked path to give a power cycle. The same holds for the matching $ad,bc$. Thus each perfect matching contains at least one marked pair. Taking one from each matching gives a common end.

The exponents may differ throughout. For condition three alone it suffices that the four ports be pairwise nonadjacent. The identified ports are one black and one white, hence have no common neighbor in a bipartite graph. No other operation decreases any degree. For a bipartite graph with exactly four bivalent ports and all other vertices cubic, counting edges on each side gives $3(|X|-|Y|)=2|T\cap X|-4$. This automatically gives two ports of each color.
