# Packing 8-cycles when intervals of nearly half the rim map to independent sets

[中文原文](eg64-extremal-half-interval-matchings.zh.md) · [Catalogue](../library.en.md#n130) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Label the vertices of the first rim $A$ of a cycle permutation graph by $i\in\mathbb Z/n$, and use the same labels for their matching partners. The edges of the second rim now form a Hamilton cycle $B$ on these $n$ labels. Independence below refers to rim edges. If two $A$-edges on four distinct labels form one perfect matching and two $B$-edges form a different one, the two matchings alternate around a 4-cycle. Restoring the matching edge at each label yields a simple 8-cycle in the original graph with four matching edges. Disjoint label sets give vertex-disjoint 8-cycles.

## Complete classification for even rim size

Let $n=2m$, $m\ge3$. Every interval of $m-1$ vertices on $A$ maps to an independent set on the second rim if and only if every $B$-edge has circular distance at least $m-1$ on $A$. Indeed, two vertices lie in a common interval of $m-1$ vertices exactly when their distance is at most $m-2$. This interval size is optimal. Using $m$ would force all $B$-edges to join antipodes, which cannot form a Hamilton cycle.

The permitted directed steps are $m,m+1,m-1$. Group the antipodes $j,j+m$ into a column with index modulo $m$. Each column has one potential vertical edge. Across the cut from column $j$ to $j+1$ there are two straight $A$-edges $x\mapsto x+1$ and two potential crossed $B$-edges $x\mapsto x+m+1$. Here $x$ is taken modulo $2m$ around the full circle, so the pairings remain distinct even at the last cut back to the first column. The cuts are distinct since $m\ge3$.

Write $k_j\in\{0,1,2\}$ for the number of crossed edges actually used across each cut, and $v_j\in\{0,1\}$ for the use of the vertical edge in the column. The two vertices of a column have total degree four in $B$, so

$$
                  k_{j-1}+k_j+2v_j=4.
$$

All $k_j$ have the same parity. If all are one, each column has a vertical edge and the crossed edges on its two sides meet different vertices in the column. Let $x_j$ be the endpoint in this column of the crossed edge to the next one. On entering that column we must follow its vertical edge to $x_{j+1}$, so $x_{j+1}=x_j+(m+1)+m=x_j+1\pmod{2m}$. Going around all $m$ columns requires $x_0=x_0+m$, a contradiction.

Thus all cuts have zero or two crossed edges. Two zero cuts would break the column circle and disconnect $B$. The possible undirected edge sets are precisely the following.

1. All cuts are double. Both crossed edges are used at each cut and there are no vertical edges. Then $B$ takes step $m+1$ and is connected exactly for even $m$, since $\gcd(m+1,2m)=\gcd(m+1,2)$.
2. Exactly one cut is empty and all others are double. The two columns at the gap have one vertical edge each, and the rest have none. Conversely, any chosen gap works. Following the crossed pairings along the remaining path of columns gives two disjoint paths. The vertical edges at the two ends join them into one Hamilton cycle.

This classifies the undirected edges pulled back from $B$. The starting point and orientation of the original second rim are arbitrary. Each double cut gives an actual 8-cycle using two straight $A$-edges and two crossed $B$-edges. On the column circle with at most one cut missing, select $\lfloor m/2\rfloor$ pairwise nonadjacent double cuts. This gives **$\lfloor n/4\rfloor$ vertex-disjoint 8-cycles**, the maximum on $2n$ vertices. For $4\mid n$ they form a spanning 8-cycle factor.

If every interval of $m-1$ vertices must also map to an independent set in the reverse direction, only the first type works for $m\ge4$. In the second type, start in a column beside the gap, take the vertical edge, then a crossed edge across the double cut on the other side. These two steps in $B$ join neighbors on $A$. Their labels lie in a common $B$-interval of $m-1$ vertices, violating the reverse condition. In the first type $m$ is even and $(m+1)^2\equiv1\pmod{2m}$, so the reverse condition holds. For $m=3$ the one-way condition simply says the rim edge sets are disjoint and is already symmetric.

## Even rim size with exceptional edges in arbitrary positions

Keep $n=2m\ge6$. Now allow an arbitrary permutation. Let $b$ be the number of $B$-edges at circular distance at most $m-2$ on $A$. With $q=\lfloor m/2\rfloor$, one can pack at least

$$
            \max\{0,\ q-\lfloor 2bq/m\rfloor\}
$$

simple 8-cycles with four matching edges each. In particular the loss is at most $b$. A bound in just one direction suffices.

Keep $k_j,v_j$ as above, with $k_j$ counting only those of the two candidate crossed edges actually present. A cut supports an 8-cycle whenever $k_j=2$ or both incident columns have vertical edges. In the latter case the two vertical edges form the third perfect matching on these four vertices and also alternate with the two straight $A$-edges. Thus even in a long run of single cuts we can close a cycle locally if both columns of an interior cut are free of exceptional endpoints. Another construction uses three consecutive single cuts $j,j+1,j+2$ with no exceptional endpoints in the middle columns $j+1,j+2$. From the unique departure vertex $x_j$, take a crossed edge followed by a vertical edge twice, reaching $x_j+2\pmod{2m}$ in four steps. Two steps on the first rim and two matching edges complete an 8-cycle. We count only the configurations using four matching edges below.

Every cut unsupported by the first two configurations has $k_j<2$ and at least one incident column without a vertical edge. Assign the cut to such a column. In a column $i$ without a vertical edge, $(2-k_{i-1})+(2-k_i)$ is exactly the number of exceptional edge ends there. The column has four $B$-edge ends and all ordinary ones are counted at those two cuts. Each assigned cut accounts for at least one missing end, so at most $2b$ cuts are unsupported. Fix a matching of size $q$ on the column circle and rotate it uniformly. Each cut is selected with probability $q/m$, so some rotation selects at most $\lfloor 2bq/m\rfloor$ unsupported cuts. Discard them to get the claimed packing.

## Odd rim size

Let $n=2m+1\ge5$. Every interval of $m$ vertices on $A$ maps to an independent set on the second rim if and only if $B$ is the step-$m$ cycle. Indeed, the only allowed distance is $m$. The two candidate neighbors are $i\pm m$, and $\gcd(m,2m+1)=1$, so the candidate edges already form a Hamilton cycle. This uniquely determines the matching up to starting point and orientation. This is a one-way extremum. For $m\ge3$, $A$-edges have distance two on $B$ since $2m\equiv-1\pmod n$, precluding the same extremum in reverse. Both directions are extremal for $n=5$.

Put $q=\lfloor n/4\rfloor$. For $x=0,2,\ldots,2(q-1)$ use the four labels $x,x+1,x+m,x+m+1$, with two straight $A$-edges and two step-$m$ edges of $B$. The sets of four are pairwise disjoint. The first two labels lie in $[0,2q-1]$ and the last two in $[m,m+2q-1]$, with $2q\le m$. Thus the odd extremum also gives $q$ disjoint 8-cycles.

If $B$ has $b$ edges of distance less than $m$, exactly $b$ of the $n$ standard undirected step-$m$ edges are missing. Translate the reference packing uniformly in $\mathbb Z/n$. It uses $2q$ distinct standard edges, each standard edge being selected with probability $2q/n$. Discard the cycles meeting missing edges. Some translate retains at least

$$
                 \max\{0,\ q-\lfloor 2qb/n\rfloor\}
$$

vertex-disjoint 8-cycles. Again only the count of exceptional edges seen from the first rim is used.

In particular, for odd $n$ even two exceptional edges still permit the maximum $\lfloor n/4\rfloor$ cycles since $4\lfloor n/4\rfloor<n$. For $n\equiv2\pmod4$ the even bound allows one exceptional edge without loss.

## Finite check

Fix the first rim and enumerate the second as tours starting at zero modulo reversal for $5\le n\le10$. Among all $204\,552$ undirected Hamilton cycles, the counts attaining the one-way extremum for $n=5,6,7,8,9,10$ are $1,3,1,5,1,5$, and the two-way counts are $1,3,0,1,0,0$. Independently enumerate the four-sets of endpoints of two disjoint $A$-edges, test the other two pairings for $B$, and directly maximize the number of disjoint feasible four-sets. The maximum is at most two in this range, and both stability bounds hold on every instance. The column count and rotation argument above prove the results for all orders.
