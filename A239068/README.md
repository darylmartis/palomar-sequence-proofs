# Minimum sizes of nonsymmetric ideal multigrades in degrees five, six and seven

Daryl Martis · AI-assisted computational verification · 6 December 2026

Two distinct multisets of $s$ integers form an ideal multigrade when their sums of powers agree in degrees $1$ through $s-1$. The **diameter** is the largest entry in either row minus the smallest. When entries must be positive, translation makes the least possible largest entry one more than the least diameter.

The following table settles the three minimum-size conjectures stated in the comments to OEIS A239068. In each row the minimizing nonsymmetric pair is unique up to translation, simultaneous reflection and exchange of the two multisets. Chen Shuwen had already found the examples. The result verified here is their minimality and uniqueness. For degree six it also establishes the unrestricted minimum in A239066, since the search found no other pair of either symmetry type at diameter at most 84. [OEIS A239068](https://oeis.org/A239068) · [OEIS A239066](https://oeis.org/A239066) · [Chen Shuwen's tables](https://eslpower.org/TarryPrb.htm)

| Degree | Least diameter | Least positive maximum | All equivalence classes through that diameter | Nonsymmetric classes |
|---:|---:|---:|---:|---:|
| 5 | 46 | 47 | 19 | 1 |
| 6 | 84 | 85 | 1 | 1 |
| 7 | 96 | 97 | 5 | 1 |

The three minimizing pairs translated to start at zero are

| Degree | First multiset | Second multiset |
|---:|---|---|
| 5 | 0, 9, 17, 34, 36, 46 | 1, 6, 24, 25, 42, 44 |
| 6 | 0, 18, 19, 50, 56, 79, 81 | 1, 11, 30, 39, 68, 70, 84 |
| 7 | 0, 7, 23, 50, 53, 81, 82, 96 | 1, 5, 26, 42, 63, 72, 88, 95 |

The computer's canonical orientation for degree six is the reflection and exchange of the displayed pair. No rescaling is included in the equivalence used for the counts.

## Why the finite search is exhaustive

Let $P(t)=\prod_{x\in X}(t-x)$ and $Q(t)=\prod_{y\in Y}(t-y)$. Newton's identities show that $P-Q$ is a constant $C$. Distinct multisets give $C\ne0$, hence the rows are disjoint. Their degree-$s$ power sums differ in absolute value by $s|C|$.

Write $W$ for the diameter. Niedbala Giraudin's Chebyshev bound gives $|C|\le W^s/4^{s-1}$. One can see the inequality by translating to $[0,W]$ and taking the monic degree-$s$ Chebyshev polynomial on that interval. Its uniform norm is $2(W/4)^s$. In the difference of its sums over $X$ and $Y$ all the lower powers cancel. The result has absolute value $s|C|$ and is bounded by $2s$ times the uniform norm. [David Niedbala Giraudin, Theorem 1](https://hexagonmath.org/pdf/2611.00618v1)

Caley gives universal divisors 7,200, 3,326,400 and 75,675,600 for sizes six, seven and eight. In size eight his Theorem 5.4.3 also permits the divisor 1,210,809,600 when $|C|<12,000\cdot75,675,600$. Here the size-eight upper bound is 440,301,256,704, within that range. The respective runs check 1,285, 2,165 and 363 positive multiples. [Tim Caley, Sections 5.4.1–5.4.3](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/15979d95-3eb1-42e3-8101-ef89e4e9bbbe/content#page=57)

Normalize the minimum to zero and exchange rows so $0\in X$. Then $|C|=|Q(0)|=\prod_{y\in Y} y$. For each positive multiple within the bound, enumerate its nondecreasing factorizations into $s$ factors from $1$ through $W$. At each completed factorization the only possible polynomial for $X$ is $Q(t)-Q(0)$. Exact repeated synthetic division at integer points in $[0,W]$ recovers its roots, including repetitions. A pair is kept exactly when all $s$ roots are recovered.

Two elementary observations shorten the enumeration. Each $|x-y|$ must divide $|C|$ because $Q(x)=Q(0)$. Also neither row can have an entry of multiplicity greater than two. At a root of $Q(t)-Q(0)$ the polynomial $Q$ is nonzero. The logarithmic derivative $Q'/Q=\sum_y 1/(t-y)$ has derivative $-\sum_y 1/(t-y)^2<0$. If $Q'$ vanishes at that root, $Q''$ is therefore nonzero. Interchanging the rows gives the same assertion for $Y$. Thus a partial factorization needs at least $\lceil s/2\rceil$ distinct surviving candidate positions for $X$.

For odd $s$, a pair is symmetric if reflection about a common center exchanges the two rows. For even $s$, reflection must preserve each row about the same center. The test uses integer pair sums, so half-integral centers are included. Every retained pair has all its power sums checked again with arbitrary-precision integers. The complete lists are in [classified.json](classified.json).

## Independent checks and replay

The Python enumerator [search.py](search.py) checks the degree-six result using direct products and derivatives in arbitrary-precision integers. It evaluates 30,899,593 complete factorizations after its compatibility filter and obtains the same single class. A second check enumerates every multiset without a divisibility filter for four small size/diameter combinations, groups by moment vectors, and compares every resulting pair.

The main search uses exact signed 64-bit integers for positive products, whose largest possible value is $96^8<2^{63}$. Polynomial coefficients and synthetic division use signed 128-bit arithmetic. Initially coefficient $j$ has magnitude at most $2^8 96^{s-j}$. After $k$ divisions each coefficient at $j$ is bounded by $2^8 9^k 96^{s-k-j}$ by the synthetic-division recurrence, since each coefficient is a sum of at most nine prior coefficients times appropriate powers of a root. The corresponding remainder satisfies the same conservative bound with at most one further factor of nine. All intermediate values fit within 128 bits.

From this directory, with Python 3.10 or later and GCC or Clang on a 64-bit Linux system, run

~~~sh
cc -std=c99 -O3 -fPIC -shared enumerate.c -o enumerate.so
python run.py
python search.py
python check.py
~~~

On Windows the same C source was built with Clang for x86-64 and LLD, exporting the function `enumerate_constant` from `enumerate.dll`. The degree-six result also follows from the published diameter inequality and Caley's list of all small-constant size-seven solutions in Section 5.4.2.
