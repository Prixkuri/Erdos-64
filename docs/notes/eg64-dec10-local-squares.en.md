# Two adjacent edges and short power cycles in a two-layer graph

[中文原文](eg64-dec10-local-squares.zh.md) · [Catalogue](../library.en.md#n082) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written result. No complete Lean proof is claimed.

Take permutations $T,B$ of a finite set, each permutation orbit of length at least three. Connect the top layer according to $T$, the bottom according to $B$, with a matching edge between equal labels. Write $U=B^{-1}TB$. The construction with four top segments below draws on [Schubr's second version](https://doi.org/10.5281/zenodo.24794725).

**Theorem.** If $U$ sends two adjacent top edges to top edges, then the graph has a simple cycle of length $4,8$ or $16$. The images may reverse direction. If there is no 5-cycle it suffices that just one top edge maps to a top edge. This is a local condition. Both $T,B$ may have multiple orbits and no global conjugacy identity is required.

## Coincidences in one cell

Write $p'=Tp,\ q=Up,\ q'=Up'$ and suppose $q'=T^\tau q$ with $\tau=\pm1$. We also have $Bq=TBp,\ Bq'=TBp'$. From $h$ to $Bh$ on top there is a three-step connection using a cross edge, one bottom edge and a cross edge.

If $B$ maps adjacent top vertices to adjacent top vertices, we obtain a 4- or 8-cycle. For disjoint original and image pairs, the two top edges with two three-step connections form an 8-cycle. Otherwise the absence of fixed points of $B$ implies it sends one original vertex to the other, giving a 4-cycle directly.

Suppose now there are no 4-, 8- or 16-cycles. The four corners $p,p',q,q'$ are distinct. The permutation $U$ has no fixed point. If $p=q'$ or $p'=q$, then $p,q$ or $p',q'$ are adjacent on top with adjacent $B$ images, already a contradiction. The four images are also distinct by injectivity. If the corners are disjoint from their images, the four top edges $pp',qq',(Bp)(Bq),(Bp')(Bq')$ and the three-step connections from each corner to its $B$ image form a 16-cycle. Distinctness of the eight labels guarantees distinct visits within each layer.

Thus an image meets a corner. In one column write the corners as $y,z$ with $Bz=TBy$. Write the other column as $T^\sigma y,T^\rho z$. The left column uses $(\sigma,\rho)=(1,\tau)$ and the right the opposite signs. Here are all possibilities.

* $By=y$ or $Bz=z$ gives a fixed point. Either $By=T^\sigma y$ or $Bz=T^\rho z$ gives a 4-cycle immediately.
* $By=z$ implies $Bz=Tz$, while $Bz=y$ implies $By=T^{-1}y$, again giving 4-cycles.
* If $By=T^\rho z$ with $\rho=-1$, then $Bz=z$. Call the remaining case $L$, where $By=Tz,\ Bz=T^2z$ and $\rho=1$.
* If $Bz=T^\sigma y$ with $\sigma=1$, then $By=y$. Call the remaining case $R$, where $Bz=T^{-1}y,\ By=T^{-2}y$ and $\sigma=-1$.

Both $L$ and $R$ give a 5-cycle with a two-step top arc, a bottom edge and two cross edges. Thus one cell suffices when there are no 5-cycles.

## Two cells cannot coexist under the exclusions

Write $y_i=T^ix,\ z_i=Uy_i$ for $i=0,1,2$. Since the $y$ labels two steps apart are distinct and $U$ is injective, the two image edges are both forward or both reversed. Let $L_i,R_i$ denote the coincidences in column $i$. Two $L$ indices cannot differ by one since adjacent $z$ labels would be sent by $B$ to adjacent vertices. Nor can they differ by two. At both positions $B$ advances two steps in the $z$ orbit, so two $B$ steps equal four $T$ steps. For orbit length at least five a two-step bottom arc, a four-step top arc and two cross edges make an 8-cycle. Length four already gives a 4-cycle, and at length three $Bz=T^2z=T^{-1}z$ also gives a 4-cycle. Two $R$ cases are analogous, moving two steps backward in the $y$ orbit. One column cannot have both $L_i,R_i$, since then top edges join $y_i,Bz_i$ and $z_i,By_i$, and bottom edges join $y_i,By_i$ and $z_i,Bz_i$. The four distinct labels give an 8-cycle.

**Forward.** The two cells require $L_0$ or $R_1$, and $L_1$ or $R_2$ respectively. Only $L_0,R_2$ remains. Thus $By_0=z_1,\ Bz_2=y_1$. Top edges $y_0y_1,z_1z_2$ and bottom edges $y_0z_1,z_2y_1$ with four cross edges make an 8-cycle. Of these labels $y_1\ne z_1$ since $U$ has no fixed point, and $y_0=z_2$ would force $y_1=z_1$ by the two $B$ edges. Other coincidences give fixed points of $T$ or $B$.

**Reversed.** Each cell can have a coincidence only in its right column. Equal types in adjacent columns have been excluded, leaving $L_1,R_2$ or $R_1,L_2$. Swap rows $y,z$ and replace $T$ by $T^{-1}$. The relation $Bz=TBy$ persists in the new notation, since $By=T^{-1}Bz$, and the two remaining cases interchange. Hence check only the first. Write
$$
 a=y_0,\ b=y_1,\ c=y_2,\quad
 g=z_2,\ f=z_1,\ e=z_0,\ d=Tz_0,\quad u=By_0,\ v=Bz_0 .
$$
These labels must give the permutation arrows
$$
 T:\ a\to b\to c,\quad g\to f\to e\to d,\quad u\to v;
 \qquad
 B:\ a\to u,\ e\to v,\ b\to e,\ f\to d,\ g\to b,\ c\to a .
$$
Besides nine distinct labels the only possible identifications are $u=g,v=f$, just $v=g$, or just $d=g$. The following tests exhaust them.

1. If the first two $T$ chains meet, $a=T^s g$ for $-2\le s\le3$. The six possibilities give respectively $c=g$ (forcing $a=b$), $b=g$ ($Bg=g$), $a=g$ ($u=b,\ v=c=e$, forcing $Be=e$), $a=f$ ($b=e$, forcing $Bb=b$), $a=e$ ($u=v$), and $a=d$ ($Bc=Bf$ forces $c=f$, then $b=g$). All fail.
2. If the third chain meets the first, $u=T^s a$ for $-1\le s\le2$. In order these give $v=a$ ($Be=Bc$), $u=a$ ($Ba=a$), $u=b$ ($Ba=Bg$) and $u=c$ ($Ba=c,Bc=a$ form a 2-cycle). Meeting the second gives $u=T^s g$ for $-1\le s\le3$. The last three choices give $v=e$ ($Be=e$), $u=e$ ($Ba=Bb$) and $u=d$ ($Ba=Bf$). The first two are precisely $v=g$ or $u=g,v=f$ in the table. If also $g=d$, they are excluded by $u=e$ or $u=d$ respectively.
3. Within one chain only $g=d$ respects the exclusion of one- and two-step orbits.

Subscripts 0 and 1 indicate top and bottom. Join the last vertex of each row back to the first. The arrows above verify the cycles directly.

| Label case | Simple cycle in the original graph |
|---|---|
| $u=g,\ v=f$ | $e_0,v_0,v_1,e_1$ |
| Only $v=g$ | $a_0,a_1,u_1,u_0,v_0,v_1,b_1,b_0$ |
| Only $d=g$ | $d_0,d_1,f_1,f_0$ |
| All distinct | $a_0,a_1,u_1,u_0,v_0,v_1,e_1,e_0,d_0,d_1,f_1,f_0,g_0,g_1,b_1,b_0$ |

## A finite counterexample for one cell

Take seven labels $p,a,q,c,d,e,f$. Prescribe partial top successors $p\to a,\ q\to c\to d,\ e\to f$ and bottom successors $p\to c\to f,\ q\to d,\ a\to e$, together with seven cross edges. Already $Up=q,\ Ua=c=Tq$. With capitals denoting bottom and lowercase top, the partial graph consists exactly of a 5-cycle $D Q q c d D$, a 9-cycle $A E e f F C P p a A$ and their joining cross edge $cC$.

Complete it to finite permutations on two layers without introducing cycles of length at most sixteen. Pair missing outgoing and incoming arcs arbitrarily on each layer and give each pending arc $h\to k$ its own letter. Take a finite group quotient on these free generators in which nonempty reduced words of lengths one through sixteen are nonidentity. Concretely, on the word ball of radius sixteen in the free group, right multiplication by each generator is a partial injection. Extend it arbitrarily to a permutation of the ball and take the group generated by the permutations. Each required word starting at the empty word has all prefixes in the ball and therefore does not return to the empty word.

Place one copy of the partial graph at each group element. An added arc with letter $\gamma$ goes from $h$ in copy $w$ to $k$ in copy $w\gamma$. This fills the unique incoming and outgoing arcs at every position of both layers. Adjacent copies have only one new undirected edge between them and the copy adjacency graph has no cycle of length at most sixteen. A simple cycle between copies using at most sixteen new edges would project to a nonempty closed trail with no repeated edge, impossible. This also introduces no permutation orbits of length one or two. The original forward cell remains but there are no 4-, 8- or 16-cycles. The construction does not require a single orbit in each layer or exclude longer power cycles.

## Local compatibility restrictions for arbitrary matchings

Thus without 4-, 8- or 16-cycles the top edges sent to top edges by $U$ form a matching, numbering at most $\sum_C\lfloor |C|/2\rfloor$ over the orbits $C$ of $T$. With no 5-cycle either, the number is zero. Let $e_q$ count labels satisfying $BTx=T^qBx$, and let $N$ be the total number of labels. For any integer $q$, if the identity holds at both $x,Ux$ then
$$
 BTUx=T^q BUx=T^{q+1}Bx=TB(Tx).
$$
This gives $TUx=UTx$. Since $U$ is a bijection at least $2e_q-N$ top edges have this property. Thus absence of 4-, 8- and 16-cycles forces $e_q\le3N/4$, and if 5-cycles too are absent, $e_q\le N/2$. Neither consequence requires $q$ coprime to the orbit lengths.

The [finite checker](../../computations/verify_dec10_local_squares.py) independently tests every reversed-case label coincidence and the partial graph for one cell. An arbitrary matching can have few local compatibilities. There is no argument yet forcing a pair of adjacent compatible edges in every counterexample. For the covering projection of general cubic graphs see [Matching edges and projected cycles](eg64-dec10-projection.en.md).
