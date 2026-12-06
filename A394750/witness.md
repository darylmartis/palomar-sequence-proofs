# The 25th Hardy–Littlewood record exists

Daryl Martis, with AI assistance · 6 December 2026

The 25th index of OEIS A394750 satisfies

$$10{,}000{,}000 < a(25) \le 1{,}011{,}775{,}363.$$

The [exhaustive comparison](extension.md) proves the lower bound. For the upper bound it suffices to exhibit a single parameter exceeding the previous record. At the odd parameter $k=1{,}011{,}775{,}363$, the discriminant $d=4k+1=4{,}047{,}101{,}453$ is prime. The constant lies strictly between 8.84968 and 8.85028. The previous record, at $k=1{,}354{,}363$, is below 8.66104. The least subsequent index beating it therefore exists.

The [first calculation](witness-1011775363.json) uses the theta-integral formula and outward-rounded arithmetic from the [initial certificate](README.md). A [second calculation](abel-1011775363.json) verifies the same strict comparison by an Abel-smoothed series. Both use the correction product through primes up to 30,000 with its explicit tail bound. They evaluate the Dirichlet series by different identities.

For the second calculation write $\chi$ for the quadratic character modulo $d$ and take $t=1/(6\sqrt d)$. Evenness of the character and its Gauss sum $\sqrt d$ give

$$L(1,\chi)=\sum_{n\ge1}\frac{\chi(n)e^{-tn}}n+
\frac1{\sqrt d}\sum_{h=1}^{(d-1)/2}\chi(h)\log\!\left(1+\frac{\sinh^2(t/2)}{\sin^2(\pi h/d)}\right).$$

Indeed, apply finite Fourier inversion to the difference of the ordinary series (by its Abel limit) and the smoothed one. Pair frequencies $h$ and $d-h$ and use $|1-e^{-t+i u}|^2=e^{-t}(4\sin^2(u/2)+4\sinh^2(t/2))$. The term independent of $h$ cancels because the character sums to zero over the half-period.

Truncate the first sum after $N=4{,}580{,}424$ and the second after $H=400{,}000$. The first omitted tail has magnitude at most $e^{-tN}/(Nt)$. The second has magnitude at most $d^2\sinh^2(t/2)/(4\sqrt d\,H)$ by $\log(1+x)\le x$ and $\sin(\pi h/d)\ge2h/d$. These errors and roundoff are included in the second interval, whose lower endpoint also exceeds 8.66104.

Using the dependencies in the initial certificate, run `python prove_witness.py 1011775363` and `python abel_check.py 1011775363`. The exact 25th index would require excluding earlier challengers throughout the remaining interval. [OEIS A394750](https://oeis.org/A394750) · [Left to Solve](https://lefttosolve.com/p/oeis-a394750)
