# Summable strong frequencies under a quadratic energy bound force a power cycle

[中文原文](eg64-cycle-matchings-with-summable-frequency-peaks.zh.md) · [Catalogue](../library.en.md#n068) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $S$ be a [matching between two cycles or a chord matching on a Hamilton cycle](eg64-four-rung-cycles-at-low-energy.zh.md), with $E(S)\le Cn^2$ and $n\to\infty$. Choose a sign $s=\pm1$. For fixed $D<\infty$ and $\eta>0$ define
$$
 L_n(D,\eta)=\sum_{\substack{(u,v)\ne(0,0),\ \|u+sv\|_n\le D\\
               |\widehat{\mathbf1_S}(u,v)|\ge\eta n}}
         |\widehat{\mathbf1_S}(u,v)|/n .
$$
**Theorem.** If $\sup_{D,\eta}\limsup_{n\to\infty} L_n(D,\eta)<\infty$, then all sufficiently large graphs in the sequence have a simple power cycle. This allows infinitely many strong frequencies with amplitudes tending to zero. With [finitely many exceptional modes](eg64-cycle-matchings-with-finitely-many-large-frequencies.en.md), every even length in an entire prescribed interval occurs with the number of cross edges bounded in terms of the number of exceptions. Here the claim concerns existence of one power cycle. Reflect the blue coordinate below so that $s=1$.

## Obtaining a continuous density from all strong frequencies

Assume infinitely many examples have no power cycle. In each term rank all nonzero frequencies by decreasing modulus of the unnormalized coefficients. The Fourier fourth-power identity gives sum at most $C$ for the fourth powers of normalized moduli, so beyond rank $r$ the modulus is at most $(C/(r+1))^{1/4}$. Pass to a diagonal subsequence on which each fixed rank's normalized complex coefficient converges and its frequency coordinate sum either has a fixed signed representative $e_i$ modulo $n$ or has shortest residue of absolute value tending to infinity. Retain ranks $i$ of the former type with nonzero limiting coefficient $c_i$, writing the frequencies as $(j_{i,n},-j_{i,n}+e_i)$. Any finite collection of retained terms eventually lies in one fixed-width band above some common positive threshold, so
$$
    \sum_{i\text{ retained}}|c_i|\le \sup_{D,\eta}\limsup L_n(D,\eta)<\infty .
$$

Map a cyclic coordinate $z\in\mathbb Z/n$ to $b_n(z)=(z/n,(j_{i,n}z/n)_i)$ in a countable product of circles. Diagonally extract again for all finitely supported integer characters, stabilizing triviality on $H_n=b_n(\mathbb Z/n)$. As in the [finite-dimensional case](eg64-cycle-matchings-with-finitely-many-large-frequencies.en.md), each finite coordinate projection has uniform measures converging to Haar probability on a closed subgroup of a finite-dimensional torus. The full uniform measures also converge weakly to Haar probability on a compact subgroup $H$. Take the compatible inverse limit of the finite projection limit groups. The projections between them are onto by the supports of the pushed-forward Haar probabilities. Finite-coordinate trigonometric polynomials are uniformly dense in the continuous functions. We need only that each fixed finite projection of $H_n$ eventually lies in its limiting subgroup.

Write $p$ for the first coordinate, $p_i$ for the retained coordinates and $e(t)=\exp(2\pi\mathrm i t)$. Define on $H^2$ the continuous function
$$
    Q(X,Y)=1+\sum_i c_i\,e(p_iX-p_iY+e_i pY).
$$
The preceding estimate gives uniform absolute convergence. This function is nonnegative with integral one. Indeed, push the matching empirical measures to the image under $(pX,pY,(p_i X-p_iY)_i)$. Each fixed integer character pulls back into a band with fixed integer coordinate sum. Keeping only the specified modes among the first $r$ original ranks gives a finite density model whose error on this test has limsup at most $(C/(r+1))^{1/4}$. Discarded terms among the first $r$ eventually escape the band or have normalized coefficients tending to zero. Let $r\to\infty$. Uniform convergence identifies the limiting pushforward with the pushforward of $Q$ times Haar probability. Since $Q$ is continuous and depends only on the image, positivity and mass one of the pushforward imply the claim as in the finite-mode case.

## Realizing the target in an open box

At a point of $Q>0$ choose two open cylinders on whose product $Q\ge c>0$. They involve only finitely many coordinates. Include the first coordinate and let $H'$ be the projection of $H$ onto these coordinates. Whenever the two projected points in $H'$ lie in the specified open sets $U,V$, we have $Q\ge c$.

Write $F=\ker(p:H'\to\mathbb T)$. Since $H'$ is a closed subgroup of a finite-dimensional torus, $F/F^0$ is finite. Let $d$ be its exponent. There is a continuous homomorphism $\sigma:\mathbb R\to H'$ satisfying $p\sigma(r)=r\pmod1$. Indeed $p$ maps $(H')^0$ onto the circle. In torus coordinates this is a nonzero integer linear form, so take a real vector on which it has value one. Hence $p$ is open. Choose two disjoint nonempty open intervals $I,J$ in $(0,1)$, points $z_U,z_V\in F$ and a symmetric open neighborhood $W$ of zero in $F^0$ such that
$$
   \sigma(r)+z_U+W\subset U\quad(r\in I),\qquad
   \sigma(r)+z_V+W\subset V\quad(r\in J).
$$
For this choose points in the open sets with different projections, take real representatives near their first coordinates and subtract the corresponding $\sigma$ values for the fiber base points. Shrink the intervals and zero neighborhood as needed. Separation of $I,J$ keeps the two kinds of arcs disjoint on a single cycle. If blue was reflected, choose $I$ disjoint from $-J$, requiring the chosen first coordinates not to be negatives of each other.

As $F^0$ is connected, $\bigcup_{m\ge1}mW=F^0$ since the union is an open subgroup. Compactness gives a fixed $m_0$ with $m_0W=F^0$. Fix $0<a<\min(|I|,|J|)/10$. For each $n$ take a power of two $P_n\in[an,2an]$ and an even $k\ge\max(6,m_0)$ with $k\equiv P_n\pmod d$. We may take $k<\max(6,m_0)+2d+2$. Pass to a subsequence fixing $k$ with $P_n/n\to\tau$ and $b_n(P_n-k)\to t$. These finite projections of the images of $b_n$ eventually lie in $H'$. In $H'$,
$$
 b_n(P_n-k)' -\sigma((P_n-k)/n)
 =(P_n-k)\bigl(b_n(1)'-\sigma(1/n)\bigr)\in F^0 .
$$
The prime denotes finite projection. The bracketed expression has first coordinate zero, hence belongs to $F$, and $d\mid P_n-k$. Passing to the limit gives $t'-\sigma(\tau)\in F^0$.

As in the finite-mode theorem divide $P_n-k$ as evenly as possible into $k$ integers as center lengths of $k/2$ forward red and $k/2$ forward blue arcs. Divide each interval $I,J$ into $k/2$ equal parts and place each arc inside its part, say starting one quarter of the way along it. The normalized center length is at most $2a/k+o(1)$, less than one eighth of each part's length. Use window half-width $\lfloor an/(100k)\rfloor$. All actual arcs are separated and the total length deviation in the congruence is below $n$. Write $r_i$ for the $2k$ limiting real centers with corresponding signs $\delta_i=\pm1$, so $\sum\delta_i r_i=\tau$. Red and blue signs balance separately, making the signed sum of the $z_U,z_V$ terms zero. Since $2kW=F^0$ and $W$ is symmetric, choose $w_i\in W$ at each center such that
$$
     \sum_i\delta_i(\sigma(r_i)+z_i+w_i)=t'\qquad
       (z_i=z_U\text{ or }z_V).
$$
This gives an exact solution inside $U,V$ and the geometric windows. Perturb the first $2k-1$ coordinates arbitrarily by sufficiently small amounts in $H'$. By continuity the last coordinate determined by the congruence stays in the required open set and window. Independent Haar free coordinates have positive probability of entering these neighborhoods and remain independent Haar on projection from $H$ to $H'$. Thus the expectation over $2k-1$ free variables at target $t$ weighted by $Q$ and the limiting geometric windows is strictly positive. On the open set each $Q$ is at least $c$ and every window is positive, and elsewhere the integrand is nonnegative.

## Transfer error for finite graphs

Let $Q_r$ keep just the retained terms among the first $r$ original ranks and the constant. Fix $r$ and subtract the model $Q_r(b_n(x),b_n(y))/n$ from the actual matching. In any fixed sum band the limsup of the maximum modulus of its unnormalized coefficients divided by $n$ is at most $\delta_r=(C/(r+1))^{1/4}$. The global sum of fourth powers for the difference is $O_C(n^4)$ independently of $r$. For the actual matching this follows from energy, and for the model its nonzero coefficients after normalization are $1,c_i$ with $\sum_i|c_i|^4\le C$. The global maximum modulus is $O(n)$. Thus on any translated line in the sum band the limsup of the $\ell^k$ norm divided by $n$ is at most $O_C(\delta_r^{1-4/k})$, and on any translated line it is $O_C(1)$. Restrict geometric window frequency shifts to width $D$, leaving total weight $O_{a,k}(1/D)$. At fixed $r$ take $n\to\infty$ then $D\to\infty$. The windowed residual on the sum line retains the bound $O_C(\delta_r^{1-4/k})$. The remaining matching and model factors have line norms divided by $n$ of size $O_C(1)$.

Since $k$ is fixed, Hölder replacement one factor at a time bounds the limsup of the difference in counts divided by $n^{k-1}$ by $O_{C,k}(\delta_r^{1-4/k})$. The model count limit at fixed $r$ is the preceding free-variable expectation with $Q_r$ in place of $Q$. This uses only weak convergence of Haar measures on finite projections, target convergence and uniform approximation of the windows. Now let $r\to\infty$. Uniform convergence $Q_r\to Q$ gives convergence of the true normalized count to the strictly positive expectation, contradicting absence of $P_n$.
