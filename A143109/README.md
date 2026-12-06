# A rigidity result for the group-invariant sharp polynomials

Daryl Martis, with AI assistance · 6 December 2026

Let $d\ge3$ be odd. The canonical sharp polynomial $f_d$ of D’Angelo and collaborators has support

$$S_d=\{(d-2j,j):0\le j\le (d-1)/2\}\cup\{(0,d)\}.$$

**Theorem.** On the line $x+y=1$, the complex linear span of the monomials in $S_d$ contains precisely the following monomials: the constant 1 and the monomials already in $S_d$. A new nonconstant monomial therefore cannot introduce a linear dependence on this support.

For the Lebl–Lichtblau question, this eliminates the canonical group-invariant sharp polynomial, and its variable swap, as an endpoint of a one-parameter family with one additional term. The argument works for every odd degree at once. For a degree with other sharp polynomials the unrestricted finiteness question remains open. The group-invariant polynomials and the sharp-degree bound are due to earlier work. [D’Angelo, Lebl and Peters](https://doi.org/10.1307/mmj/1197056463) · [Lebl and Lichtblau](https://arxiv.org/abs/0808.0284) · [Left to Solve A143109](https://lefttosolve.com/p/oeis-a143109)

## Two points on the same line

Let $z$ be a primitive $d$th root of unity and $g(x,y)=(zx,z^2y)$. Every monomial in $S_d$ is invariant under $g$, since each exponent pair $(u,v)$ satisfies $d\mid u+2v$. Suppose the restriction of $M=x^a y^b$ to the line is the restriction of a linear combination $F$ of these invariant monomials. For real coefficients an equality on the real line extends to the complex line by substituting $y=1-x$ and using the polynomial identity theorem.

Consider $P=(1+z^{-1},-z^{-1})$. Both $P$ and $gP=(1+z,-z)$ are on $x+y=1$. The two coordinates of $P$ are nonzero since $d\ge3$ and $z\ne-1$. Thus

$$M(P)=F(P)=F(gP)=M(gP)=z^{a+2b}M(P),$$

so $d\mid a+2b$. The univariate restriction $x^a(1-x)^b$ has degree exactly $a+b$. Hence $a+b\le d$. The only possibilities for $a+2b$ are $0,d,2d$. They give the constant, an exponent on the line $a+2b=d$, or $(0,d)$, respectively. These monomials really belong to the span. In particular, the classical identity $f_d=1$ on $x+y=1$ supplies the constant.

The restrictions of the monomials of $S_d$ are themselves linearly independent. Evaluating a zero relation at $x=0$ kills every term except $y^d$. The remaining terms have pairwise distinct univariate degrees $d-j$. This proves the assertion about adding a monomial.

## Why this rules out a family

With support fixed, normalization on the line imposes linear equations on the coefficients. Two distinct normalized polynomials with that support give a nonzero linear relation on it by subtraction. If a family has a canonical sharp endpoint and one more monomial in its interior, its support is $S_d$ plus one nonconstant monomial. The theorem rules out this relation. The constant-term-zero normalization here is the one used in the original paper and in the Left to Solve statement.

The argument also applies at any degree where all sharp polynomials are canonical up to swapping the variables. A positive-dimensional family would have a bounded coefficient segment, since evaluation at $(1/2,1/2)$ bounds each nonnegative coefficient. Each endpoint loses a term. At least one endpoint retains the original degree, because the original polynomial is a convex combination of the endpoints. The sharp-degree bound then makes that endpoint sharp. Known complete classifications in small degrees are due to Lebl, Lichtblau and their predecessors. The new conclusion is uniform for the canonical support, independently of whether a given degree has been classified. [Degree-19 and degree-21 classification](https://arxiv.org/abs/1302.1441)

## Lean verification

[SharpSupport.lean](SharpSupport.lean) proves the two-point test for a general diagonal transformation and any common eigenvalue. Its theorem `weight` specializes the test to a primitive root and an arbitrary finite sum of weight-zero monomials. The theorem `degree_classification` checks the final classification of nonnegative exponent pairs. Both compiled in Lean 4.33.1, and both axiom audits reported only `propext`, `Classical.choice` and `Quot.sound`. The polynomial-degree and family arguments are given above in ordinary mathematics.
