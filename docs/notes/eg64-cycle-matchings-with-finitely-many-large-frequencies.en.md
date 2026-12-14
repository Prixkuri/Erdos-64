# Finitely many arbitrarily moving large frequencies still force power cycles

[中文原文](eg64-cycle-matchings-with-finitely-many-large-frequencies.zh.md) · [Catalogue](../library.en.md#n065) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Use the numbering, unnormalized Fourier transform and additive energy $E(S)$ from [Exact length windows for two tracks and a Hamilton cycle](eg64-four-rung-cycles-at-low-energy.en.md). Suppose $n\to\infty$, $E(S)\le Cn^2$ and there are at most $K$ nonzero frequencies, allowed to vary arbitrarily with $n$, outside which and the origin
$$
    \max |\widehat{\mathbf1_S}(u,v)|=o(n).
$$
Then for all sufficiently large $n$, every even integer in $[n/2,n]$ for two cycles or $[n/4,n/2]$ for one Hamilton cycle is the length of a simple cycle. The number of cross edges or chords can depend on the target length and is bounded in terms of $K$ alone. In particular both graphs contain power cycles. Large frequencies may have orders tending to infinity and need not satisfy any fixed integer relations among themselves in the original groups.

## Fixing moving frequencies as torus coordinates

Suppose there is a counterexample subsequence and choose a missing even length $T_n$ in each term. Close the exceptional frequencies under negation, remove zero and repetitions and pass to a subsequence fixing their number $h\le2K$. Denote them by $(u_i,v_i)$, $1\le i\le h$, and arrange that $c_{i,n}=\widehat{\mathbf1_S}(u_i,v_i)/n$ converge to $c_i$ respectively. Define the single-coordinate homomorphism
$$
  b_n(t)=(t,u_1t,v_1t,\ldots,u_ht,v_ht)/n\pmod1
     \quad\text{and}\quad H_n=b_n(\mathbb Z/n)\subseteq\mathbb T^{1+2h}.
$$
The first coordinate ensures injectivity. Pass to another subsequence so that for every integer character, whether it is identically one on $H_n$ eventually stabilizes. Let $\Lambda$ consist of the integer vectors eventually trivial there, and let $H$ be their common kernel. The lattice $\Lambda$ is finitely generated, so $H_n\subseteq H$ for all sufficiently large $n$. Integer Smith normal form writes $H$ as a product of circles and finite cyclic groups and shows that its annihilator is exactly $\Lambda$. For each integer character its Haar probability average on $H_n$ eventually equals its Haar probability average on $H$, either zero or one. Uniform trigonometric polynomial approximation of continuous functions now gives weak convergence of the finite uniform measures to Haar probability on $H$.

Let $\chi_i(X,Y)$ be the product of the positive exponential characters of the $u_i$ coordinate of $X$ and the $v_i$ coordinate of $Y$. On $H^2$ put
$$
      Q(X,Y)=1+\sum_{i=1}^h c_i\chi_i(X,Y),\qquad B=h+1.
$$
The empirical matching measures $n^{-1}\sum_{(x,y)\in S}\delta_{(b_n(x),b_n(y))}$ converge weakly to $Q$ times Haar probability on $H^2$. Indeed, first use the polynomial with coefficients $c_{i,n}$ as density on $H_n^2$. Its finite Fourier coefficients retain those of the matching exactly at the origin and the listed modes and vanish elsewhere, since the listed original frequencies are distinct for each $n$. Testing the empirical measure and this model against any fixed torus character gives error at most the assumed $o(n)/n$. Now apply $c_{i,n}\to c_i$ and weak convergence of Haar measures. Thus $Q$ is real and nonnegative with integral one and $Q\le B$.

Write $D=H/H^0$ for the finite component group. The first projection $p:H\to\mathbb T$ is onto by uniformity of the original first coordinate. It also maps $H^0$ onto the circle since the image is a closed subgroup of finite index. Thus every component's Haar probability projects to uniform circle measure. Let $\mathcal P\subset D^2$ be the component pairs on which $Q$ is not identically zero. Their fraction is at least $1/B$. On each such pair $Q$ is strictly positive almost everywhere. It is a nonzero trigonometric polynomial in circle coordinates. In one dimension it has only finitely many zeros. In higher dimensions take a coefficient in the last coordinate that is not identically zero, then use induction and Fubini.

## Choosing the number of cross edges on the component group

Let $Z=\{A-B':(A,B')\in\mathcal P\}\subset D$. At most $|D|$ pairs yield any difference, hence $|Z|\ge |D|/B$. Set $J=\langle Z-Z\rangle$. Since $Z$ lies in one coset of $J$, $d=[D:J]\le B$. Every element of $J$ is a sum of at most $2B$ elements of $Z-Z$. Indeed, take a shortest path in the Cayley graph of $J$ with step set $Z-Z$. The translates of $Z$ by vertices at steps $0,2,4,\ldots$ are pairwise disjoint. An intersection would put a difference of these vertices in $Z-Z$, shortening the path. All translates lie in the same coset of $J$, so their number is at most $|J|/|Z|\le B$.

Choose an even $k\ge\max(6,4B)$ with $k\equiv T_n\pmod d$. We can take $k\le\max(6,4B)+2B$. Pass to a subsequence fixing $k$ with $b_n(T_n-k)\to t$ in $H$. Its image in $D$ belongs to $J$, since $d\mid T_n-k$ and multiplication by $d$ annihilates $D/J$. Thus write the target component as a sum of $k/2$ elements of $Z-Z$, padding with zeros. Connect $1\to2,3\to4,\ldots$ by red arcs and $2\to3,4\to5,\ldots,k\to1$ by blue arcs. The congruence for actual length minus $k$ is
$$
      \sum_{i=1}^k(-1)^i(x_i-y_i)=T_n-k\pmod n.
$$
The representation above chooses a pair $(A_i,B_i)\in\mathcal P$ for each cross edge so $\sum_i(-1)^i(A_i-B_i)$ is the component of $t$.

## Limiting count for the actual congruence

On the original coordinates place triangular windows $W_i$ as in the [six-arc and general even-arc constructions](eg64-four-rung-cycles-at-low-energy.en.md). All centers are functions of $T_n,n,k$, and the half-width is $\lfloor n/(100k)\rfloor$. First pass to a subsequence with $T_n/n$ convergent, so the normalized centers converge. Each discrete one-dimensional triangular window is a circle tent function restricted to the grid, with normalized half-width tending to $1/(100k)$. They uniformly approximate the corresponding continuous tents.

Replace the matching density in the original count by $Q(b_n(x),b_n(y))/n$. The density difference has maximum unnormalized Fourier coefficient $o(n)$ and global sum of fourth powers of moduli $O_{C,K}(n^4)$, using $E(S)$ for the matching and at most $h+1$ coefficients for the model. Thus on any translated diagonal its $\ell^k$ norm is $o(n)$, and the corresponding norms for matching and model are both $O_{C,K}(n)$. Using the window frequency $\ell^1$ norm of one and $k$-factor Hölder to replace one factor at a time, the weighted counts differ by $o(n^{k-1})$.

The model count divided by $n^{k-1}$ is exactly the following expectation. Choose $2k-1$ coordinates independently and uniformly from $H_n$, then use the target $b_n(T_n-k)$ and the coefficients $\pm1$ to determine the last coordinate uniquely so that the signed sum equals the target. For the resulting $k$ pairs take the product of their respective $Q$ and $W_i$ factors. There are $n^{2k-1}$ choices of the free variables and each model cross edge density includes $1/n$. By weak convergence of finite products, convergence of the target and uniform approximation of the windows, this expectation converges to the continuous one with $H_n$ replaced by $H$ and target by $t$.

In the limiting expectation first require the free coordinates to lie in their specified components $A_i,B_i$, an event of positive probability. The last coordinate automatically lies in its required component. Conditional on the event the free coordinates are independent with Haar law in their own components. Each cross edge also has product Haar law on its pair of components. For the edge with the determined coordinate, use a free coordinate from another edge. Given all remaining variables, its coefficient $\pm1$ makes the determined coordinate uniform. Thus all $Q$ factors are simultaneously strictly positive with conditional probability one.

The first projections of the $2k-1$ free coordinates remain independent and uniform. Require them to lie in small intervals about their respective window centers of half-width less than $1/(4k)$ times the limiting window half-width. Since the signed center sum is the first projection of the limiting target, the determined coordinate is also in the middle half of its window. Thus all windows are positive simultaneously with positive conditional probability. The continuous expectation is positive, contradicting the absence of $T_n$ in view of the $o(n^{k-1})$ error. For one cycle the windows in the first and second halves retain their original separation, so the proof applies as well.

## Controlling only one family of diagonal bands

The theorem still holds if for some $s\in\{-1,1\}$ and the same set of at most $K$ moving exceptions, we require only that for every fixed $D$ the maximum coefficient in $\|u+s v\|_n\le D$ outside the exceptions and origin is $o(n)$. There is no additional pointwise requirement outside these bands. First take $s=1$.

On the counterexample subsequence pass further so the distance of each exception from the diagonal tends to infinity or its signed residue is fixed. The former eventually never enter any fixed band, so discard them. After adjoining conjugates the remaining at most $2K$ terms have the form $(j_i,-j_i+e_i)$ with $e_i$ fixed integers. Now take
$$
 b_n(t)=(t,j_1t,\ldots,j_ht)/n\pmod1.
$$
Obtain $H$ and the first projection $p$ as above. Let $p_i$ denote additional coordinate $i$ and define the continuous homomorphism
$$
 \Phi:H^2\to\mathbb T^{2+h},\qquad
 (X,Y)\mapsto(pX,pY,p_1X-p_1Y,\ldots,p_hX-p_hY).
$$
The limiting polynomial $Q$ retaining the origin and the listed modes factors through $\Phi$, since the exceptions correspond to $p_iX-p_iY+e_i pY$. Now compare empirical and model measures only on integer characters of the image of $\Phi$. On the finite grid their pullbacks are $(a+\sum_i r_i j_i,b-\sum_i r_i j_i)$ with fixed coordinate sum $a+b$. By the band hypothesis each such test still has error $o(1)$. Thus the limiting empirical pushforward equals $\Phi_*(Q\,d\mathrm{Haar}_{H^2})$, a nonnegative probability measure. As $Q$ is continuous and constant on each fiber of $\Phi$ and Haar measure on $H^2$ has full support, $Q\ge0$ with integral one. The component pairs $\mathcal P$ and all arithmetic choices can be used unchanged.

For count replacement, the actual residual still has global fourth-power sum $O_{C,K}(n^4)$ and maximum coefficient $O_K(n)$. Thus its $\ell^k$ norm on any translated diagonal is $O_{C,K}(n)$, improving to $o(n)$ in each fixed-width sum band by the maximum bound $o(n)$ and $k\ge6$. After placing geometric windows, restrict the shifts of both coordinates in the window frequency convolution to shortest residues of absolute value at most $D$. This part queries only the band of width $2D$. The remaining window frequency coefficients have total $\ell^1$ mass $O_k(1/D)$, so the limsup of the residual line norm divided by $n$ is $O_{C,K,k}(1/D)$. Let $D\to\infty$ to get $o(n)$. The Hölder argument and positivity of the main term are unchanged.

For $s=-1$ count on the blue track in coordinates $y'=-y$. The actual length formula in $(x,y')$ still uses a sum band. For one cycle choose the blue segment in $y'$ as the reflection of the second half in original coordinates, keeping all red and blue arcs separated in the original graph. The signs and component choices are made on the reflected permutation, so the proof still applies.

Consequently for any $C$ and fixed $K$ there are $D<\infty$, $\epsilon>0$ and an order threshold such that every power-cycle-free candidate satisfying $E(S)\le Cn^2$ above that threshold has more than $K$ distinct nonaxis modes of modulus at least $\epsilon n$ in the width-$D$ band in **each direction**. Otherwise take bandwidth $j$, threshold $1/j$ and orders tending to infinity for successive terms. At most $K$ exceptions within each band would then give a subsequence contradicting the theorem. The inverse thresholds depend on $K$. The global fourth-power bound still permits infinitely many normalized peaks tending to zero.
