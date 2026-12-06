# A smaller certified challenger for the 25th record

Daryl Martis, with AI assistance · 6 December 2026

The 25th index of [OEIS A394750](https://oeis.org/A394750) satisfies

$$10{,}000{,}000 < a(25) \le 933{,}139{,}663.$$

The [lower bound](extension.md) uses an exhaustive comparison. For the upper bound take $k=933{,}139{,}663$. Its discriminant $4k+1=3{,}732{,}558{,}653=53{,}611\cdot69{,}623$ is squarefree and congruent to 5 modulo 8, so its quadratic character is even and primitive. The [theta calculation](witness-933139663.json) gives $8.67421<C(k)<8.67480$, above the previous record of less than 8.66104.

The [independent Abel calculation](abel-933139663.json) proves the comparison again. The even primitive quadratic Gauss sum is $\sqrt d$ for this positive fundamental discriminant, so the [same Fourier identity and tail bounds](witness.md) apply. This calculation uses 4,398,840 terms in the smoothed series and 2,000,000 frequencies in the Fourier correction.

Run `python prove_witness.py 933139663` and `python abel_squarefree.py 933139663` using the dependencies in [the verification report](README.md). These calculations establish an improved upper bound. The least challenger in this interval remains to be identified.
