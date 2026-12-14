# A power-of-two length lemma for binary choices on a cycle

[中文原文](alternating-hex-lengths.zh.md) · [Catalogue](../library.en.md#n003) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $j\ge3$, $z=(z_0,\ldots,z_{j-1})\in\{0,1\}^j$ and suppose $L_0=j+|z|$ is even. Here $|z|$ is the number of ones and indices are modulo $j$. For any prescribed position $u$ one can choose $x\in\{0,1\}^j$ with $x_u=0$ so the following value is a power of two.

$$L(x)=j+2|x|+|z\mathbin\oplus\delta x|,\qquad (\delta x)_i=x_i\mathbin\oplus x_{i+1}.$$

Thus if the only extra constraint is that a pair of positions must not both be one, use either member of the pair as $u$.

## Attainable scores

Put $F(x)=(L(x)-L_0)/2$. Split the contribution of each $x_i$ to $|x|$ equally between its incident edges to obtain

$$F(x)=\sum_{i:z_i=0}(x_i\lor x_{i+1})+\sum_{i:z_i=1}(x_i\land x_{i+1}).$$

Indeed, the contribution of one edge is $(x_i+x_{i+1}+(1-2z_i)(x_i\oplus x_{i+1}))/2$, the maximum or minimum of the endpoint bits respectively. Call them OR and AND edges.

Open the cycle at $u$ into a path of $j$ edges starting at zero. Leave the last bit free for now. For a processed prefix let $A,B$ denote the score sets with final bit zero and one, and put $U=A\cup B$. For every prefix $U$ is an integer interval starting at zero. For the empty prefix $U=\{0\}$. On appending an OR edge the new union is $A\cup(U+1)$ with $0\in A$ by the all-zero choice. For an AND edge the union becomes $U\cup(B+1)$, adding at most the next integer. Both preserve the interval property.

Now fix the final bit at zero as well to agree with $u$. Even with this restriction the attainable scores include zero and **every integer** in $[2,j-2]$.

- If an AND edge meets $u$, orient the path to make it the last edge. It scores zero, leaving the end of the first $j-1$ edges free and giving a full interval of scores. Set all free bits to one. Only the first edge can lose a point among these $j-1$ edges, so the interval reaches at least $j-2$.
- If both edges at $u$ are OR edges, then setting every free prefix bit to one scores one on every prefix edge. Thus the first $j-2$ edges attain every score in $[0,j-2]$. If the penultimate edge is AND, set the predecessor of the final vertex to zero. The last two edges score zero and the prefix end remains free. If the penultimate edge is also OR, set that vertex to one. The last two edges both score one, giving all of $[2,j]$. The all-zero choice always gives zero.

For nonconstant $z$ at least two pairs of consecutive edges have different types, and at least one has common vertex distinct from $u$. Set just that vertex to one to get $F=1$. For $z$ all ones set two adjacent vertices distinct from $u$ to one, again giving one point.

## Choosing a power of two

Take the least power $P\ge L_0$. If $P=L_0$ use all zeros. Otherwise $P/2<L_0$. Since $L_0\ge4$ and $P/2,L_0$ are both even, $P\le2L_0-4$. The required score $q=(P-L_0)/2$ satisfies

$$1\le q\le L_0/2-2\le j-2.$$

The interval and single-score constructions give $q$ except possibly when $z$ is all zero and $q=1$. Then $P=j+2$. Aim for $2P$ instead, requiring score $j/2+2$. Put ones at $k$ consecutive positions avoiding $u$ and zeros elsewhere. All edges are OR edges so exactly $k+1$ score. With $1\le k\le j-1$ this realizes $[2,j]$. Since $j$ is even and at least four, the required $j/2+2$ lies in this interval. This proves the lemma.

## Independent enumeration at small orders

For $3\le j\le12$ fix $x_0=0$ and compute all values from the original XOR formula. Cyclic shifts cover any prescribed position. The check includes 4,092 parity-compatible choices of $z$ and 5,592,400 pairs $(z,x)$. Every $z$ admits a power of two, the stated score interval and, when $z\ne0$, score one. Here is the Python check.

```python
for j in range(3, 13):
    mask = (1 << j) - 1
    choices = []
    for x in range(0, 1 << j, 2):
        rotation = ((x << 1) & mask) | (x >> (j - 1))
        choices.append((2 * x.bit_count(), x ^ rotation))
    for z in range(1 << j):
        initial = j + z.bit_count()
        if initial % 2:
            continue
        lengths = {j + w + (z ^ change).bit_count() for w, change in choices}
        assert any(length & (length - 1) == 0 for length in lengths)
        assert all(initial + 2*q in lengths for q in range(2, j-1))
        assert not z or initial + 2 in lengths
```
