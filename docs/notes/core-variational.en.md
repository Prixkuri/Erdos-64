# A lower bound on the nonbacktracking spectral radius from chain lengths

[中文原文](core-variational.zh.md) · [Catalogue](../library.en.md#n015) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $Z$ be a finite graph of degrees two and three. Set aside components that are cycles and suppress each maximal chain with all internal vertices of degree two into an edge of a cubic multigraph $K$. Write $m=|E(K)|>0$ and let $\ell_e$ be the original number of edges of the chain for $e$. For any real $r>1$ the following is sufficient.

$$\frac1m\sum_e\frac1{1+r^{\ell_e}}>\frac13\quad\Longrightarrow\quad \rho(B_Z)>r.$$

Here $B_Z$ is the nonbacktracking matrix on directed edges. Use $Q(r)=(r^2-1)I+D-rA$, with $A,D$ the adjacency matrix and diagonal degree matrix of $Z$. Put $x=1$ at every cubic vertex and zero on the components set aside. At position $i$ from one end of a chain of length $\ell$ put

$$x_i=\frac{r^i+r^{\ell-i}}{1+r^\ell}.$$

Both end values are one and interior vertices satisfy $(r^2+1)x_i=r(x_{i-1}+x_{i+1})$, so their coordinates of $Q(r)x$ vanish. At each cubic end the chain contributes $rx_1=1+(r^2-1)/(1+r^\ell)$. Summing over ends, counting both ends of every loop, gives

$$x^{\mathsf T}Q(r)x=(r^2-1)\left(|V(K)|-2\sum_e (1+r^{\ell_e})^{-1}\right).$$

Under the stated condition this is negative. For sufficiently large $R$, $Q(R)$ is positive definite. Continuity of the smallest eigenvalue gives some $R>r$ with $\det Q(R)=0$. The Ihara–Bass determinant identity on directed edges makes $R$ a real eigenvalue of $B_Z$, so its spectral radius strictly exceeds $r$.

For $r_0=\sqrt2$ put $f(x)=1/(1+r_0^x)$. This function is strictly convex and decreasing on $x>0$, with $f(2)=1/3$. If the mean chain length is at most two and at least a fraction $p>0$ of the chains have length one, sum the tangent bound at two edge by edge, retaining the exact gain at one, to get

$$\frac1m\sum_e f(\ell_e)\ge\frac13+p\big(f(1)-f(2)+f'(2)\big)>\frac13.$$

The margin depends only on $p$. More generally the mean may increase to $2+\kappa$ at a cost of at most $|f'(2)|\kappa$ on the right. Moreover for $r\ge r_0$, $|\partial_r(1+r^\ell)^{-1}|\le \ell/(4r_0)$. With bounded mean chain length and a positive margin one can increase $r$ by a fixed positive amount. This independently gives the uniform spectral margin needed in the [short-cycle transversal argument](short-cycle-packing.zh.md).
