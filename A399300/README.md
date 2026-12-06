# Five further exact terms of A399300 and four unconditional existence bounds

Daryl Martis, with AI assistance · 6 December 2026

For an even number $N$, list in increasing order the primes $p\le N/2$ for which $N-p$ is prime. Soroosh Hemmati's A399300 asks for the **least** $N$ whose $k$th prime on that list is the smallest prime $q$ allowed by the congruence conditions in A398545. The published A399300 entry ends at $k=10$, a term due to Sean A. Irvine. [A399300](https://oeis.org/A399300) · [A398545](https://oeis.org/A398545) · [Left to Solve](https://lefttosolve.com/p/oeis-a399300)

| Position $k$ | Target prime $q$ | Least even $N$ |
| --- | --- | --- |
| 11 | 47 | 168,478,035,660 |
| 12 | 53 | 1,418,575,498,620 |
| 13 | 59 | 186,460,616,596,380 |
| 14 | 61 | 79,287,805,466,244,270 |
| 15 | 67 | 14,094,050,870,111,867,550 |

Four more positions have unconditional witnesses, giving the following upper bounds. Minimality at these four positions remains open.

| Position $k$ | Target prime $q$ | A verified even $N$, hence an upper bound |
| --- | --- | --- |
| 16 | 73 | 47,710,850,533,373,130,180 |
| 17 | 79 | 1,620,784,518,619,319,026,050 |
| 18 | 83 | 2,845,372,542,509,911,868,266,890 |
| 19 | 89 | 630,134,041,802,574,490,482,213,990 |

The [results file](goldbach-results.json) includes every verified prime in each prefix. The old and new calculations concern different objects. Earlier researchers identified the prime constellations. The contribution here is to classify every compatible Goldbach prefix, derive the sequence values and prove the displayed existence bounds. The earlier [conditional Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/109677) concerns existence under a primes-in-tuples hypothesis.

## Why the search is exhaustive

Write $P_q$ for the odd primes up to $q$. A set $T$ of prospective Goldbach primes is admissible if it omits at least one residue class modulo every prime. Only primes $r\le |T|$ need testing. If $q$ occurs in the desired position, $N\ge 2q$, so every partner $N-p\ge q>k$. For every prime $r\le k$, the $k$ primes in the prefix must therefore avoid $N\bmod r$. The prime 2 cannot be a Goldbach prime for these $N$.

Conversely, fix an admissible $k$-element prefix $T\subseteq P_q$ ending at the target $q$. Suppose the translated offsets $h+(q-p)$ for $p\in T$ are prime, with $h\ge q$. Then $N=h+q$ realizes $T$ if $N$ is even. There cannot be an extra Goldbach prime below $q$, since that would give an admissible set of $k$ smaller primes, contrary to the defining minimality of $q$. This also follows by checking every prime in $P_q$ explicitly at the witnesses.

The program [patterns.py](patterns.py) starts from $P_q$. For each prime $r\le k$, it branches over the residue class to omit and discards pools of fewer than $k$ primes or pools missing $q$. Equivalent surviving pools are merged. Every admissible prefix survives at least one branch. At each of the nine targets every resulting pool has exactly $k$ elements. [derived.py](derived.py) also repeats the test at every smaller odd prime and verifies there was no admissible prefix there.

The numbers of admissible prefixes for $k=11,\ldots,19$ are respectively 2, 1, 1, 1, 1, 6, 4, 4, 4. At $k=14$ and $15$, the unique offset patterns are precisely those of the published prime-constellation sequences A257168 and A257307. Their first listed starts exceed the target in each case. Adding 61 and 67, respectively, proves the two minima. At $k=16,17,18,19$ a catalogued pattern gives a witness, but several other admissible prefixes remain possible. [14-prime pattern](https://oeis.org/A257168) · [15-prime pattern](https://oeis.org/A257307) · [16-prime pattern](https://oeis.org/A257370) · [Primary prime-constellation archive](https://www.pzktupel.de/smarchive.php)

## Independent verification at positions 11, 12 and 13

The first search considers residues of even $N$ modulo $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$. It preserves every residue where the target survives and at least $k$ shifts remain possible. It checks small sums directly to allow a complementary prime to equal a sieving prime. For larger sums it removes progression indices incompatible with the required count modulo primes through 251, then computes the exact prefix of every survivor using FLINT primality tests. The search reproduces Sean Irvine's tenth term as a control.

The [second search](independent.py) enumerates fixed $k$-tuples of prime shifts first, builds their permitted residues by the Chinese remainder theorem, and directly sieves each resulting progression. A failed strong probable-prime test is used only to reject a composite. Every tuple passing that screen is tested by exact trial division through the square root for every potential Goldbach prime. The two searches agree on all three minima. The 12- and 13-prime starts independently recovered here already appear in A213601 and A214947. [12-prime constellation](https://oeis.org/A213601) · [13-prime constellation](https://oeis.org/A214947)

The archive credits Jörg Waldvogel for the 17-prime witness, Waldvogel and Peter Leikauf for the 18-prime witness, and Raanan Chermoni and Jarosław Wróblewski for the 19-prime witness. The reported Goldbach conclusions use their prime records as inputs.

```sh
gcc -std=c99 -O3 -fPIC -shared filter.c -o filter.so
python -m pip install numpy python-flint
python solve.py 190000000000000 10 11 12 13
python independent.py 11 12 13
python derived.py
```
