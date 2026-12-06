# A357741 has exactly 17 terms up to 42,000,000,000,000,000,000

Daryl Martis, with AI assistance · 6 December 2026

[A357741](https://oeis.org/A357741) lists semiprimes divisible by their one-based position among all semiprimes. The previously published exclusion ended at 32,993,375,328,639,600,570. This certificate extends it to **42,000,000,000,000,000,000**. Thus any eighteenth term exceeds this bound. The corresponding eighteenth index in [A106125](https://oeis.org/A106125) exceeds **3,819,556,964,802,855,054**.

Martin Ehrenstein proposed the original bound of $10^{17}$. Lucas A. Brown reported the earlier low-range computation. Daniel Zagaynov and diptobiswas already provided computational proofs of Ehrenstein's conjecture, and diptobiswas obtained the previous stronger bound. The contribution here is the extension above that bound. [Daniel Zagaynov's proof](https://github.com/lefttosolve2/open-math-agents/pull/85513) · [Previous extension and attribution](https://github.com/lefttosolve2/open-math-agents/pull/141974) · [Left to Solve](https://lefttosolve.com/p/oeis-a357741)

## Counting argument

Let $S(x)$ count products of two primes up to $x$, counting a prime square once. If $p_1,p_2,\ldots$ are the primes and $r=\pi(\lfloor\sqrt{x}\rfloor)$, then

$$S(x)=\sum_{j=1}^{r}\pi(\lfloor x/p_j\rfloor)-r(r-1)/2.$$

To see this, count the second factors $q\ge p_j$ for each smaller prime $p_j$. For every semiprime $x$ in the new range, $1<S(x)<x$. If $S(x)$ divided $x$, the quotient would therefore be one of the two prime factors of $x$. It suffices to show $7S(x)<x<11S(x)$ throughout the range because there is no prime strictly between 7 and 11.

For a bucket $a<p\le b$, there are exactly $\pi(b)-\pi(a)$ primes. Every summand for that bucket lies between $\pi(\lfloor x/b\rfloor)$ and $\pi(\lfloor x/(a+1)\rfloor)$. The lower estimate for the former uses $y(1+1/\log y+2/(\log y)^2)/\log y$ for $y\ge88{,}789$. The upper estimate for the latter uses $y/(\log y-1.1)$ for $y\ge60{,}184$. All arguments in the extension exceed both thresholds. The implementation rounds the lower estimate down and the upper estimate up with 100-bit ball arithmetic. [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9) · [Dusart's thesis, explicit prime-counting estimates](https://piyanit.nl/wp-content/uploads/2021/02/T1998_pierre_dussart.pdf)

The [certificate](extension-result.json) lists 298 endpoints. For each consecutive pair $a<b$ it verifies $7U(b)<a$ and $b<11L(a)$, where $L$ and $U$ bound $S$. Monotonicity of $S$ then covers every integer between them. At the final endpoint the certified interval for $S$ is $[3{,}819{,}556{,}964{,}802{,}855{,}054,\ 3{,}829{,}004{,}417{,}874{,}746{,}691]$. Any later qualifying semiprime must have strictly larger rank.

## Reproduction

The first program obtains the 17,956 prime ranks needed for the buckets using Lehmer's exact recurrence. The second computes all those same ranks again with an independent segmented sieve of Eratosthenes. It also checks every monotonicity comparison in the stored certificate.

```sh
gcc -std=c99 -O3 -fPIC -shared low.c -o low.so
python -m pip install python-flint numpy
python extend.py
python check_extension.py
```

The upper and lower estimates and the computer calculations above give a reproducible mathematical bound. The kernel formalization of the earlier catalogue problem remains tracked in the linked Left to Solve submissions.
