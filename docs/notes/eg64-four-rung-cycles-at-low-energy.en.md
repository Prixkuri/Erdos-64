# Long four-rung cycles in matched cycles of nearly minimum additive energy

[中文原文](eg64-four-rung-cycles-at-low-energy.zh.md) · [Catalogue](../library.en.md#n141) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Label each rail cycle by $\mathbb Z/n$. The perfect matching gives $S=\{(x,\pi(x))\}$. Write $E(S)$ for the number of ordered quadruples from $S$ satisfying $a+b=c+d$. If a sequence of matchings satisfies $E(S)=(2+o(1))n^2$, then for all sufficiently large $n$, **every** integer $n/2\le T\le n$ is the length of at least $c n^3$ simple cycles, each using exactly four matching edges. Here $c>0$ is absolute, and the counted cycles may share vertices. Take the largest power of two at most $n$ for a power cycle. The hypothesis is stronger than the [full matching energy bound $o(n^3)$](eg64-energy-of-the-entire-cycle-matching.en.md) necessary for a sequence of potential counterexamples.

## Spectrum along the two diagonal directions

Use the unnormalized Fourier transform $\widehat f(u,v)=\sum_{x,y}f(x,y)e^{-2\pi i(ux+vy)/n}$ and put $G=\mathbf1_S-1/n$. The permutation takes one point in each row and column, so $\widehat G$ vanishes on both axes. The remaining $(n-1)^2$ terms have sum of squared moduli $n^2(n-1)$ and sum of fourth powers of moduli $n^2 E(S)-n^4$. With $m_n=n^2/(n-1)$ this yields the identity

$$
 \sum_{u,v\ne0}\bigl(|\widehat G(u,v)|^2-m_n\bigr)^2
       =n^2\bigl(E(S)-2n^2\bigr).
$$

In particular $E(S)\ge2n^2$. On any frequency line of the form $(a\pm j,b\pm j)$ the sum of fourth powers off the axes is at most $2nm_n^2+2n^2(E(S)-2n^2)$, with axial terms zero. Thus the $\ell^4$ norm of $\widehat G$ is uniformly $o(n)$ on all these lines.

Take $w=\lfloor n/1000\rfloor$ and define a triangular window $b=(\mathbf1_I*\mathbf1_{-I})/w$ for $I=\{0,\ldots,w-1\}$ using unnormalized convolution. Its support has distance less than $w$ from zero, and it is at least $1/2$ at distance at most $w/2$. Its normalized Fourier coefficients are nonnegative and sum to $b(0)=1$. Thus the absolute normalized coefficients of the product $W(x,y)=b(x-x_0)b(y-y_0)$ of two translated windows sum to one. Write $\widehat{WG}$ as a weighted sum of translates of $\widehat G$. Minkowski's inequality along frequency lines still gives a uniform $\ell^4$ norm of $o(n)$.

On the same lines $\widehat{W/n}$ has $\ell^4$ norm at most $n$. The constant density $1/n$ has only the origin frequency with unnormalized coefficient $n$, and the same weighted sum of translates applies. Thus $\widehat{W\mathbf1_S}$ also has a uniform $O(n)$ bound on these lines.

## Expressing exact length by one congruence

Split $T-4$ into four integers $d_1,\ldots,d_4$ differing by at most one. Put $u=\lfloor n/10\rfloor$ and $v=\lfloor3n/5\rfloor$. Place window centers on the red rail in order $1,2,3,4$ at

$$
 u,\ u+d_1,\ v,\ v+d_2 ;
$$

and on the blue rail in order $2,3,4,1$ at $u,u+d_3,v,v+d_4$. The red and blue coordinates of each index determine a two-dimensional window $W_i$. The windows on either rail are disjoint and avoid zero. Choose matching points $(x_i,y_i)$ in their respective windows. Connect $1$ to $2$ and $3$ to $4$ forward on the red rail, and $2$ to $3$ and $4$ to $1$ forward on the blue rail. The two arcs on each rail are disjoint, so following them alternately with the four matching edges gives a simple cycle. Its length is exactly

$$
 4+(x_2-x_1)+(x_4-x_3)+(y_3-y_2)+(y_1-y_4).
$$

The center coordinates give $T$, and perturbations within the windows have total effect less than $8w<n$. Thus it suffices to prescribe length $T$ modulo $n$. Each matching point belongs to a unique one of the four windows, so distinct quadruples give distinct cycles.

Count quadruples satisfying the congruence with weight $\prod_i W_i(x_i,y_i)$. By character orthogonality on the cyclic group the count is $1/n$ times a frequency sum. At each frequency $j$ the summand is a unit phase times four factors $\widehat{W_i\mathbf1_S}(\pm j,\pm j)$, with signs determined by the two coordinates of each point in the length expression. Replace the four occurrences of $\mathbf1_S$ one at a time by $1/n$. Each difference has one factor $\widehat{W_iG}$ and three others of $\ell^4$ norm $O(n)$. Hölder's inequality bounds the cost per replacement by $n^{-1}o(n)O(n)^3=o(n^3)$ uniformly over the chosen $T$.

With all four factors replaced by $1/n$, choose any seven of the eight center coordinates and perturb each by an integer of absolute value at most $\lfloor w/20\rfloor$. The remaining coordinate has coefficient $1$ or $-1$, giving a unique perturbation to obtain exactly $T$. Its magnitude is at most $7w/20$. All eight window factors are at least $1/2$, so the uniform model gives a main term of at least $2^{-8}n^{-4}(2\lfloor w/20\rfloor+1)^7=\Omega(n^3)$. After absorbing the error we retain a positive absolute multiple of $n^3$. Each weight is at most one, proving the result.

## More rungs and single Fourier coefficients

Write $M=\max_{u,v}|\widehat G(u,v)|$ and $A_4=n^2E(S)-n^4$. Fix even $k\ge4$. If

$$
 \min\{nM^k,\ M^{k-4}A_4\}=o(n^k),
$$

each integer $n/2\le T\le n$ occurs as the length of at least $c_k n^{k-1}$ simple cycles with exactly $k$ rungs, where $c_k>0$ depends only on $k$. In particular $M=o(n^{3/4})$ suffices for the four-rung conclusion. If $E(S)=O(n^2)$ and $M=o(n)$, six rungs suffice. If we know only $M\le n^{1-\delta}$, any fixed even $k\ge4$ with $k\delta>1$ works.

Indeed, the sum of $k$th powers of moduli on any translated diagonal frequency line is bounded by the smaller of the displayed terms. The second comes from the global fourth-power sum $A_4$. Localization by triangular windows keeps the $\ell^k$ norm on each line at $o(n)$, and the localized spectra of the uniform and matching densities still have bounds $O(n)$ on lines.

Number the rungs cyclically from $1$ through $k$. Connect $1$ to $2$, $3$ to $4$ and so on forward along the red rail. On the blue rail connect $2$ to $3$, $4$ to $5$ and so on through $k$ to $1$ forward. Split $T-k$ as evenly as possible into integer center lengths of the arcs, each $T/k+O(1)$. Put the $k/2$ arcs on each rail into successive equal divisions of its circle, starting each at the left endpoint of its interval rounded down plus $\lfloor n/(5k)\rfloor$. The arc center lengths are between $n/(2k)+O(1)$ and $n/k+O(1)$ in intervals of length $2n/k+O(1)$. Thus after placing windows of half-width $w=\lfloor n/(100k)\rfloor$, the arcs stay disjoint and avoid zero, and the cycle stays simple. Both coordinates of each chosen point have coefficients $\pm1$ in the length expression and the length deviates from $T$ by at most $2kw<n$.

Expand the congruence indicator in characters as before, using $k$-factor Hölder in place of four-factor Hölder. The total error from successive replacements is $o(n^{k-1})$. In the uniform model choose $2k-1$ of the $2k$ coordinates and perturb each from its center by at most $\lfloor w/(4k)\rfloor$. The remaining perturbation is unique and at most $w/2$ in absolute value. This gives a uniform main term of $\Omega_k(n^{k-1})$. The two windows of each rung uniquely identify its index, giving distinct cycles.

For example a uniform random permutation satisfies $M=O(\sqrt{n\log n})$ with probability tending to one, so the four-rung result applies simultaneously throughout the interval. For each off-axis frequency the unnormalized coefficient has mean zero. Reveal the permutation row by row. Given a common history and two possible columns for the next row, a transposition of columns pairs the two sets of completions bijectively. The paired coefficients differ by at most four in modulus of the difference, so the Doob martingales of the real and imaginary parts each have increments bounded by four. Azuma's inequality gives $\Pr(|\widehat G(u,v)|\ge t)\le4\exp(-t^2/(64n))$. Sum over fewer than $n^2$ frequencies.

### Closing on a single Hamilton cycle

For a cubic graph on $n$ vertices with a specified Hamilton cycle, use cyclic coordinates on it and write the remaining perfect matching as $\pi$, a fixed-point-free involution. Put $S=\{(x,\pi(x)):x\in\mathbb Z/n\}$, counting each chord in both directions. Both sufficient conditions above apply, with $k=4$ for nearly minimum energy and the corresponding even $k$ for the general spectral criterion. Now each integer $n/4\le T\le n/2$ has at least $c'_k n^{k-1}$ simple cycles with exactly $k$ chords. In particular this includes the largest power of two at most $n/2$.

Use the first half of the circle exclusively for the former red windows and the second half for blue. Divide each half into $k/2$ intervals of length $n/k+O(1)$, shifting each arc's central start by $\lfloor n/(10k)\rfloor$ from its interval's left endpoint. Center lengths are between $n/(4k)+O(1)$ and $n/(2k)+O(1)$. With the same half-width $w=\lfloor n/(100k)\rfloor$ all arcs are mutually disjoint on the original Hamilton cycle. The line bound from the fourth-moment variance holds for this $w$ as well. Each selected chord has a unique orientation from the first half to the second, so counting with the directed set $S$ creates no duplication. The rest of the orthogonality argument and main-term calculation is identical.

## Permutations attaining this energy

Let $q$ be a prime power, $n=q-1$ and $g$ a generator of $\mathbb F_q^\times$. Define a permutation on the multiplicative group by $F(t)=t+1$ for $t\ne-1$ and $F(-1)=1$. Take $\pi(x)=\log_g F(g^x)$. This is the patched translation construction on the multiplicative group of a finite field. Its repeated differences are studied systematically in the work on permutation ambiguity by [Panario, Sakzad, Stevens and Wang](https://people.math.carleton.ca/~wang/papers/AmbiguityDeficiency.pdf).

Fix nonzero $d\in\mathbb Z/n$. Except at $t=-1,-g^{-d}$, the exponential image of the vertical difference $\pi(x+d)-\pi(x)$ equals $(g^dt+1)/(t+1)$ for $t=g^x$. This fractional linear transformation has nonzero determinant $g^d-1$, so the other $n-2$ terms are distinct. Restoring the two exceptions gives a sum of squared multiplicities of at most $n+6$ for each $d$, maximized when both new values repeat one old value. Horizontal difference zero contributes $n^2$, so $2n^2\le E(S)\le n^2+(n-1)(n+6)$. Thus the four-matching-edge result applies at infinitely many actual orders.

The single Hamilton cycle model also has cubic examples of nearly minimum energy. Take a sufficiently large odd prime power $q$ and again put $n=q-1$. On $\mathbb F_q^\times$ use $F(t)=1-t$ except that $1$ and $1/2$ are paired together. The other elements are already paired, giving a fixed-point-free involution. At most two matching edges coincide with cycle edges in the Hamilton cycle given by powers of $g$. Any ordinary coincidence in a suitable orientation satisfies $1-t=gt$, with at most one solution, and the exceptional pair contributes at most one more. For each coincident edge $xy$, choose a matching edge $ab$ with both endpoints outside $x,y$ and all their cycle neighbors. This is possible for large enough order. Replace $xy,ab$ by $xa,yb$, neither a cycle edge. At most two operations give a simple cubic Hamiltonian graph whose resulting $F$ still agrees with $1-t$ except at at most ten points.

For each nonzero $d$ the ratio $F(g^d t)/F(t)$ agrees except at at most twenty positions with the same invertible fractional linear transformation $(1-g^d t)/(1-t)$. Restoring at most $s$ exceptions to a list of distinct values gives sum of squared multiplicities at most $n+s(s+1)$, attained by concentrating all exceptions at one old value. Thus $E(S)=2n^2+O(n)$, and the four-chord theorem for one cycle also applies at infinitely many orders.

## Counterexamples of bounded quadratic energy require correlation in both diagonal directions

Write $\|z\|_n=\min_{h\in\mathbb Z}|z+hn|$. For each constant $C$ there exist $L_C<\infty$, $\epsilon_C>0$ and an order threshold such that the following holds in both the matched-cycle and Hamiltonian models. If $E(S)\le Cn^2$ and the graph has no power cycle, then for each sign $s\in\{-1,1\}$ some off-axis frequency $(u,v)$ satisfies

$$
   \|u+s v\|_n\le L_C,\qquad |\widehat G(u,v)|\ge\epsilon_C n .
$$

The frequencies may differ between the two directions. If in one direction the maximum coefficient in every fixed-width band of width $L$ is $o(n)$, then the six-rung or six-chord count holds throughout the respective length interval.

When all red and blue arcs are traversed forward, the two length coefficients at each rung have opposite signs and the untranslated frequency line is $u+v=0$. Reverse the arcs within all blue intervals and exchange the centers of their endpoints. Now the coefficients have equal signs and the untranslated line is $u-v=0$. The actual arc lengths and disjointness are preserved.

For $0<\|h\|_n\le n/2$ the normalized one-dimensional coefficients of the triangular window are bounded by $n/(4w\|h\|_n^2)$ using a geometric sum and $\sin(\pi \|h\|_n/n)\ge2\|h\|_n/n$. Thus the absolute coefficients of a two-dimensional window outside $|a|,|b|\le D$ sum to $O(n/(wD))=O(1/D)$, since $k=6$ is fixed and indices use shortest representatives. The $\ell^6$ norms on all translated frequency lines are $O_C(n)$ since $A_4\le Cn^4$ and $M\le n$. In the window convolution, distant translations therefore contribute a total $O_C(n/D)$ to the $\ell^6$ norm on a line. If the coefficients in the corresponding band of width $2D$ are at most $\epsilon n$, each nearby translated line has sum of sixth powers at most $(\epsilon n)^2A_4$, contributing at most $C^{1/6}\epsilon^{1/3}n$ to the norm after weighting. Choose $D$ large and then $\epsilon$ small to make the total six-factor Hölder replacement error less than half the uniform main term. We get all stated lengths and hence the two necessary frequencies for a counterexample.

**Both frequencies can be required at the same scale position.** After increasing $L_C$ and decreasing $\epsilon_C$, there is a single $j\in\mathbb Z/n$ such that both coordinate squares of half-width $L_C$ centered at $(j,j)$ and $(j,-j)$ contain an off-axis Fourier coefficient of modulus at least $\epsilon_C n$. Coordinate differences are measured by $\|\cdot\|_n$.

Reverse just one blue arc in the six-arc construction. Its two endpoints use like-sign frequency lines and the remaining four use opposite-sign lines. For each frequency $j$ write $P_i(j)$ for the spectral factor of the windowed matching and $U_i(j)$ for the corresponding uniform factor. Both are $O(n)$ pointwise and have $\ell^4$ norm $O_C(n)$ over the line. The latter follows from the window's $\ell^1$ convolution bound and the global fourth-power sum, with only the origin frequency initially present in the uniform model.

Suppose for every $j$ one of the squares of half-width $2D$ has $\widehat G$ everywhere of modulus less than $\epsilon n$. At $j=0$ the two squares coincide, so for $\|j\|_n\le D$ the coefficients in either direction remain below $\epsilon n$ after frequency shifts of half-width $D$. The window frequency tail mass is $O(1/D)$, so $|P_i(j)-U_i(j)|\le(\epsilon+O(1/D))n$. Replace factors successively for these frequencies. In each error term bound another factor by $O(n)$ and use $\ell^4$ Hölder for the other four.

For $\|j\|_n>D$ the uniform model contributes only through distant window coefficients, so $|U_i(j)|=O(n/D)$ for every factor. By assumption one direction at this frequency has only small coefficients in the square of half-width $D$. Each of the six factors $P_i(j)$ using that direction is at most $(\epsilon+O(1/D))n$ in modulus. Conjugate symmetry for real functions preserves the bound when both center signs are reversed. For the full product, partition these $j$ into at most six classes according to a chosen small factor and again use the pointwise bound on a second factor and $\ell^4$ norms on four. Do likewise for the uniform product. Combining high and low frequencies and dividing by $n$, the counts differ by at most $O_C(\epsilon+1/D)n^5$. Choose $D,\epsilon$ to make this less than half the uniform main term. This gives six-rung or six-chord cycles throughout the interval, a contradiction.

## Arbitrary periodic bias of fixed modulus

Let the fixed positive integer $d$ divide $n$ and put $m=n/d$. Suppose $E(S)=O(n^2)$ and the maximum Fourier modulus outside the $d$-torsion subgroup

$$
   \{(rm,sm):0\le r,s<d\}
$$

is $o(n)$. Then every **even integer** in $[n/2,n]$ for two cycles and $[n/4,n/2]$ for a single Hamilton cycle occurs as a simple cycle length. The number of rungs or chords is an even $6\le k\le2d+4$ depending on the target residue modulo $d$. In particular both graphs have power cycles.

Choose the most populated of the $d^2$ residue cells $(a,b)$ of the matching. It contains at least $n/d^2=m/d$ points. In this cell write $x=a+dx',\ y=b+dy'$ and retain the actual matching to obtain a partial matching $V$ in $\mathbb Z_m^2$. Write its density as $|V|/m^2=\alpha/m$ with $1/d\le\alpha\le1$. Extend any nontrivial frequency $(u,v)\in\mathbb Z_m^2$ to the original group and expand the two residue indicators. Then $\widehat{\mathbf1_V}(u,v)$ is a linear combination of $d^2$ original coefficients at $(u+rm,v+sm)$ with weights of modulus $1/d^2$. They are all outside the indicated torsion subgroup, so the largest Fourier modulus of $\mathbf1_V-\alpha/m$ is $o(m)$. Additive equalities in the cell persist in the original coordinates, yielding $E(V)\le E(S)=O_d(m^2)$. Thus for fixed $k\ge6$ the global fourth-power sum after centering is $O_d(m^4)$ and the $\ell^k$ norm on each translated line is $o(m)$.

Given an even target $T$ in the interval, choose $k\equiv T\pmod d$ from $6,8,\ldots,2d+4$, which is always possible. Use $k$ actual matching edges from the cell and split $(T-k)/d$ as evenly as possible into $k$ central arc lengths in compressed coordinates. The original red and blue arc lengths are exactly $d$ times their compressed lengths, and the matching edges still have length one, giving total $T$. For two cycles each central length is between $m/(2k)+O_d(1)$ and $m/k+O_d(1)$, and for one cycle between $m/(4k)+O_d(1)$ and $m/(2k)+O_d(1)$. The window construction above keeps the original arcs disjoint. In the single-cycle case the linear margins between the two halves absorb the bounded shifts by $a,b$. Use the same $k$-factor Hölder argument and $2k-1$ free perturbations in compressed coordinates. The uniform main term gains a factor $\alpha^k$, still guaranteeing at least $c_d m^{k-1}$ of the required simple cycles. The argument allows unequal matching counts among residue cells.
