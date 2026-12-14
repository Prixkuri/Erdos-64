# A degree bound when a vertex deletion leaves a bipartite graph

[中文原文](bipartite-hub-density.zh.md) · [Catalogue](../library.en.md#n008) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite simple graph of minimum degree at least three with no 4- or 8-cycle, and let $H=G-x$ be bipartite with classes $U,W$. Write $S=N_G(x)$ and $F=G-(S\cup\{x\})$. On side $W$ put $k=|S\cap W|$ and let $r$ count those vertices of $S\cap W$ isolated in $G[S]$. Then

$$
 |U\cap V(F)|\ \ge\ \max\{3k-2r,\ 2k+r\}\ \ge\ 7k/3 .
$$

Interchanging the sides and adding gives $10d_G(x)\le3(|G|-1)$. If every edge at $x$ lies on a triangle, or none does, then $4d_G(x)\le |G|-1$.

**Basic restrictions.** Every vertex other than $x$ has at most one neighbor in $S$, since two would give a 4-cycle. Thus the nontrivial part of $G[S]$ is a matching and $F$ has minimum degree at least two. Let $T$ be the vertices of $F\cap U$ with a neighbor in $S$. Label each $t\in T$ by its unique neighbor in $S$. Every $s\in S\cap W$ has at least one neighbor in $F$, and at least two if isolated in $G[S]$. Thus all $k$ labels occur and $|T|\ge k+r$.

Two distinct vertices of $T$ at distance two in $F$ have different labels, since equal labels give a 4-cycle. The ends of any four-edge simple path in $F$ with both ends in $T$ must have equal labels, since otherwise the two labels and $x$ close an 8-cycle. Also a six-edge simple path $t_0,w_1,t_1,w_2,t_2,w_3,t_3$ cannot have all four $t_i$ in $T$. Otherwise $t_0,t_2$ share a label $a$, while $t_1,t_3$ share a distinct label $b$. Then $t_0,w_1,t_1,b,t_3,w_3,t_2,a,t_0$ is an 8-cycle.

**One representative per label.** Choose one vertex of $T$ for each label, forming a set $Y$. Call a vertex of $F\cap W$ shared if it has at least two neighbors in $Y$. Each $y\in Y$ has at most one shared neighbor. Through two such neighbors we could reach two other representatives, giving a 4-cycle if they coincide and a four-edge simple path with different end labels otherwise. Every shared vertex has at most one neighbor in $Y$ whose label is matched in $G[S]$. Two such labels would both lie on side $W$, on different matching edges. The matching edges give two three-edge routes from the representatives to $x$, forming an 8-cycle with the two-edge path through the shared vertex.

Every shared vertex thus has a representative neighbor with isolated label, and each of these $r$ representatives is adjacent to at most one shared vertex. There are at most $r$ shared vertices and at most $2r$ representatives adjacent to them. Removing shared vertices from the at least two neighbors of each $y$ in $F$ leaves at least $2k-2r$ distinct neighbors $w$, each adjacent to just one representative $y$. Continue from each $w$ to another neighbor $z\in U\cap V(F)$. Necessarily $z\notin Y$. The resulting $z$ are distinct, since coincidence for two $w$ of the same representative gives a 4-cycle and coincidence for different representatives gives a four-edge path with differently labeled ends. Thus $|U\cap V(F)|\ge 3k-2r$.

**Using all labeled vertices together.** Now call a vertex of $F\cap W$ with at least two neighbors in $T$ a multiple neighbor. Call $t\in T$ a center if it has at least two multiple neighbors, and ordinary otherwise. Two centers cannot have a common multiple neighbor $w$. Indeed, from two such centers $c,c'$ use distinct additional choices of multiple neighbors $v,v'$ respectively to reach $t,t'\in T$ with $t\ne c$, $t'\ne c'$. The 4-cycle restriction gives $v\ne v'$, $t\ne c'$, $t'\ne c$. If $t\ne t'$, then $t,v,c,w,c',v',t'$ is the forbidden six-edge path. If $t=t'$, then $t,c'$ are at distance two via $v'$ and also have a simple four-edge path via $v,c,w$, forcing their labels to be both equal and different.

Every ordinary $t$ has a neighbor $p_t$ in $F$ adjacent to no other vertex of $T$. Choose another neighbor $z_t$ of $p_t$ in $F$, necessarily in $(U\cap V(F))\setminus T$. Distinct ordinary vertices have distinct $p_t$. Ordinary vertices with different labels also have distinct $z_t$, since a coincidence would give a four-edge simple path with differently labeled ends.

For every center $c$ choose through two different multiple neighbors $w,w'$ further neighbors $t,t'$ in $T$. The 4-cycle restriction gives $t\ne t'$. Both are ordinary, since no two centers share a multiple neighbor. They have the same label by the four-edge simple path $t,w,c,w',t'$. Moreover $z_t\ne z_{t'}$, since otherwise $t,w,c,w',t',p_{t'},z_t,p_t,t$ is an 8-cycle. Neither $p_t$ nor $p_{t'}$ is a multiple neighbor. The ordinary pairs chosen for distinct centers are disjoint. Reusing an ordinary vertex would give either two centers sharing a multiple neighbor or an ordinary vertex with two multiple neighbors.

Write $C$ for the number of centers and $D$ for the number of labels used by their chosen pairs. A label chosen by $j\ge1$ centers occurs at least $2j$ times, exceeding its required minimum of one or two occurrences by at least $2(j-1)$. Thus

$$
 |T|\ge k+r+2(C-D).
$$

Let $b$ count labels occurring only on centers, so $b\le C$. The other $k-b$ labels each contribute at least one $z_t$, and the $D$ labels among them chosen by centers each contribute at least two distinct $z_t$. Hence

$$
 |(U\cap V(F))\setminus T|\ge k-b+D.
$$

Adding and using $b,D\le C$ gives $|U\cap V(F)|\ge2k+r$. Finally the first bound is at least $7k/3$ for $r\le k/3$, and the second is at least $7k/3$ for $r\ge k/3$.
