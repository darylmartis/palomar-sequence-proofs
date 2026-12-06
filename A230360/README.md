# Empty lengths and a positive term in the base-three/base-four digit problem

Daryl Martis, with AI assistance · 6 December 2026

Let a(n) count integers of base-four length n whose digits in bases three and four are all 0 or 1. The lower asymptotic density of the lengths with a(n)=0 exceeds **0.457181960**. Thirteen consecutive zero terms occur infinitely often. One such run is **a(16,322,462) through a(16,322,474)**. In the other direction, the explicit integer in [witness-5000.json](witness-5000.json) has 5,000 base-four digits, 6,309 ternary digits, and 3,010 decimal digits, so **a(5000)>0**.

Burrell and Yu proved a lower bound of about 0.36907, described an additional gain of about 0.0115, and asked for the lower density in Question 6.4. We evaluate further gaps using their geometric method and certify the result using integer arithmetic. The exact lower density and the infinitude of positive terms both remain open. [Burrell and Yu, *Digit expansions of numbers in different bases*, Theorem 1.4 and §6.2](https://arxiv.org/abs/1905.00832) · [OEIS A230360](https://oeis.org/A230360) · [Left to Solve](https://lefttosolve.com/p/oeis-a230360)

## From missing ratios to empty digit lengths

Suppose a positive integer simultaneously has the required expansions and leading powers $4^m$ and $3^k$. Its normalized base-four and ternary values $U=x/4^m$ and $V=x/3^k$ begin with 1. The allowed tails give $1\le U\le4/3$ and $1\le V\le3/2$. The ratio $V/U=4^m/3^k$ therefore lies between $3/4$ and $3/2$. Represent each ratio modulo multiplication by 3 in the interval $[3/4,9/4)$. Its logarithm in base three, taken modulo one, advances by the irrational number $\log_3 4$ at each step of $m$. Irrationality follows from unique factorization. These logarithms are uniformly distributed. Any open interval $(a,b)$ of impossible ratios in this circle therefore forces a zero at a set of lengths of asymptotic density $\log(b/a)/\log 3$. The OEIS index is $n=m+1$.

Retain $i=11$ digits after the leading base-four digit and $j=14$ after the leading ternary digit, padding finite expansions by zeros. Let $u$ and $v$ be the corresponding integer prefixes. Then

$$
\frac{u}{4^i}\le U\le\frac{u+1/3}{4^i},\qquad
\frac{v}{3^j}\le V\le\frac{v+1/2}{3^j}.
$$

Every possible ratio lies in one of the closed quotient intervals obtained by dividing the smallest possible $V$ by the largest possible $U$ and the largest $V$ by the smallest $U$. There are $2^{25}=33,554,432$ prefix pairs. [density.py](density.py) rounds the closed intervals outward to multiples of $2^{-42}$, merges them and records the open complement. Including the outer gap from $3/2$ to $9/4$ gives 257,035 disjoint gaps.

[check.py](check.py) independently generates the two sets of prefixes and tests each gap against all candidate intervals by integer comparisons. It lower-bounds each logarithm using the first ten terms of $2(t+t^3/3+t^5/5+\cdots)$ for $t=(b-a)/(b+a)$, rounding downward. It upper-bounds $\log 3$ by applying the same series at $t=1/2$ with a rational geometric remainder. The certified sum of logarithmic gap lengths divided by $\log 3$ exceeds $457181960/10^9$.

## A recurring run of thirteen

Take the open interval with endpoints $8435417337835/2^{42}$ and $8435417407866/2^{42}$. Each step multiplies the ratio by $4/3$ and divides by 3 when needed to return to the basic interval. For each of the first thirteen iterates (starting at iterate zero), [run_certificate.py](run_certificate.py) directly verifies that every allowed pair of prefixes misses the entire rotated interval. This positive-length interval is visited infinitely often by the irrational rotation. Exact rational bounds on logarithms also put $4^{16322461}/3^{20596652}$ inside it, giving the stated explicit run. [runs.py](runs.py) contains the search that found the interval.

## Reproduction

Run the following from this folder using Python 3.11 or newer. The gap certificate is generated locally. Its SHA-256 with LF line endings is `b960f2fcc9739f32a507d9a9a1b03b126a09dcc129e0161d3582dd4f1a2813ab`.

```sh
python density.py 11 14
python check.py gaps-11-14.json
python run_certificate.py
python runs.py gaps-11-14.json
python witness.py 5000 16 120000
```

The witness search recursively intersects integer intervals for compatible prefixes and tries the larger overlap first. Either expansion in the witness file reconstructs the same integer by positional evaluation. [DigitWitness.lean](DigitWitness.lean) proves `0 < a 5000` using the definitions in the Left to Solve statement. Lean 4.33.1 checked the proof and reported only its standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The density and recurrence proofs above use the separate rational certificates.
