# Certified record constants for the quadratics x² + x − k

Daryl Martis · AI-assisted computational proof · December 6, 2026

**Result.** The 23rd term of OEIS A394750 is **752293** and the 24th is **1354363**. Hugo Pfoertner identified both candidates on April 2, 2026. This computation certifies their indices, including the absence of an intervening record. The following intervals are rounded outward. [OEIS A394750](https://oeis.org/A394750) · [Left to Solve](https://lefttosolve.com/p/oeis-a394750)

| Index | Parameter $k$ | Interval for the Hardy–Littlewood constant |
|---|---:|---:|
| 23 | 752293 | [8.20753234, 8.20761455] |
| 24 | 1354363 | [8.66094641, 8.66103314] |

The full scan checked every odd $k$ from 1 through 1354363, totaling 677182 inputs. Every even $k$ has constant zero because the polynomial has two roots modulo two. The scan recovered the 22 previously listed records. It used tighter bounds for 188 nonrecord comparisons and handled an exact tie with the incumbent algebraically. The [scan report](result.json) lists the record intervals and comparisons requiring refinement. The [cross-check report](crosscheck.json) gives the two final constants from an independent formula for the Dirichlet $L$-value.

### From an Euler product to a finite comparison

For odd $k$ write $D=4k+1=df^2$ with $d$ squarefree. Then $d\equiv5\pmod8$ is a positive fundamental discriminant. Let $\chi_d(m)=(d/m)$ be its primitive quadratic character and write $C_d$ for the constant at discriminant $d$. At each odd prime $p$ the number of roots is $1+(D/p)$, so the local factor is $1-(D/p)/(p-1)$. At two the local factor is 2. Dividing the odd local factors by those of $1/L(1,\chi_d)$ gives

$$C_d=\frac{4}{3L(1,\chi_d)}\prod_{p>2} b_p,\qquad
b_p=\begin{cases}1-1/(p-1)^2&\chi_d(p)=1,\\1+1/(p^2-1)&\chi_d(p)=-1,\\1&\chi_d(p)=0.\end{cases}$$

The remaining product converges absolutely. For a cutoff $P>2$ the absolute error in its logarithm is at most $1/(P-2)$, since $|\log b_p|\le 1/(p-2)^2$. For $D=df^2$ restore the missing local factors by multiplying $C_d$ by the exact rational number $\prod_{p\mid f}(p-1)/(p-1-\chi_d(p))$. With the same $d$, these rational factors can be compared directly, including equality. The underlying ordered Euler product for a real nonprincipal character at one is the classical Dirichlet product. [Keith Conrad, *Hardy–Littlewood Constants*](https://kconrad.math.uconn.edu/articles/hlconst.pdf)

### Bounds for L(1)

Put $E_1(x)=\int_x^\infty e^{-u}\,du/u$. The quadratic theta transformation gives

$$L(1,\chi_d)=\sum_{m\ge1}\chi_d(m)\left[\frac{\operatorname{erfc}(m\sqrt{\pi/d})}{m}+
\frac{E_1(\pi m^2/d)}{\sqrt d}\right].$$

Indeed $\theta(t)=\sum_{m\ge1}\chi_d(m)e^{-\pi m^2t/d}$ satisfies $\theta(t)=t^{-1/2}\theta(1/t)$ by Poisson summation and the positive quadratic Gauss sum. Splitting the Mellin integral $\sqrt d\,L(1,\chi_d)=\int_0^\infty\theta(t)t^{-1/2}dt$ at one gives the displayed formula. [NIST Digital Library of Mathematical Functions, Dirichlet L-functions](https://dlmf.nist.gov/25.15)

Take $M=4(\lfloor\sqrt d\rfloor+1)$. For $m>M$ both special functions are bounded by $e^{-\pi m^2/d}$. Monotonicity and comparison with the integral from $M$ show the omitted sum has absolute value at most $(1+\sqrt d/M)e^{-16\pi}/(8\pi)<2^{-40}$. This bound also covers the smallest conductor, five.

The scan groups conductors by $s=\lfloor\sqrt d\rfloor$. At term $m$, the variable $m/\sqrt d$ lies between grid indices $\lfloor8192m/(s+1)\rfloor$ and $\lceil8192m/s\rceil$, divided by 8192. Both special functions decrease. The verifier evaluates the endpoints with Arb ball arithmetic and rounds outward to multiples of $2^{-40}$. It also bounds $1/\sqrt d$ between $1/(s+1)$ and $1/s$. A signed-integer sum of those intervals gives a rigorous lower bound for each primitive $L$-value. For these inputs the grid indices fit in 32 bits. Each sum has fewer than 10000 terms with endpoint magnitudes below $32\cdot 2^{40}$, well within signed 64-bit arithmetic. [FLINT ball arithmetic](https://flintlib.org/doc/arb.html)

The resulting upper bound for each challenger's constant is compared with a rigorous lower bound for the incumbent. Overlapping bounds trigger a direct evaluation at the precise conductor, followed by successively tighter Euler-product cutoffs if needed. The program raises an error if the intervals do not establish the required comparison. The cutoff values used on this run are in the scan report.

### Independent check at the two proposed records

For a primitive even positive quadratic discriminant the finite Fourier identity gives

$$L(1,\chi_d)=-\frac{2}{\sqrt d}\sum_{a=1}^{(d-1)/2}\chi_d(a)\log\!\left(2\sin\frac{\pi a}{d}\right).$$

This follows by expanding $-\log(2\sin\pi x)$ in its cosine series, applying the quadratic Gauss sum, and pairing $a$ with $d-a$. An Abel limit justifies the expansion. The second program computes the finite sum with Arb. It obtains the characters from square residues modulo the independently factored conductors $3009173=37\cdot167\cdot487$ and $5417453=41\cdot229\cdot577$. The Fourier intervals overlap the theta-based intervals in both cases. A cutoff of 200000 in the absolutely convergent correction gives the displayed enclosures for $C$.

### Reproduce

The Python programs require NumPy and python-flint. The recorded run used python-flint 0.9.0. Linux build and run commands follow.

~~~sh
python -m pip install numpy python-flint==0.9.0
cc -std=c99 -O3 -fPIC -shared bounds.c -o bounds.so
python verify.py --output result.json
python crosscheck.py
~~~

On 64-bit Windows the two exported C functions are named <code>bounds</code> and <code>characters</code>. The recorded run used Clang targeting x86_64-pc-windows-msvc and LLD with <code>/dll /noentry /nodefaultlib /export:bounds /export:characters</code> to create <code>bounds.dll</code>. The first verifier also accepts an odd <code>--last</code> endpoint for a shorter replay. The second always checks both proposed records.
