# A common exclusion through 10¹⁰⁰⁰ for two maximal-digit conjectures

Daryl Martis, with AI assistance · 6 December 2026

For an integer $k\ge2$, count the bases $b\ge2$ in which the digit $b-1$ occurs in the expansion of $k$. Through $10^{1000}$ inclusive, exactly **8** integers have count two and exactly **25** have count three. These are precisely the published terms of A337536 and A337143. The largest are 256 and 562,578 respectively. The earlier OEIS lower limits for a possible next term were $10^{100}$ and $3.8\times10^{12}$ respectively. A finite bound leaves the two finiteness conjectures open. [Two-base sequence](https://oeis.org/A337536) · [Three-base sequence](https://oeis.org/A337143)

## Why every integer is covered

Both 2 and $k+1$ always qualify. In base 2, a positive integer has a leading 1. In base $k+1$ its only digit is $k$. No larger base can qualify. Thus it suffices to find two further distinct bases $b,c$ in $[3,k]$ to rule out membership in both sequences.

Suppose $\lfloor x/b^e\rfloor=q$ with $q\bmod b=b-1$. Every integer from $x$ through $(q+1)b^e-1$ has the same digit $b-1$ at position $e$. Each ordinary certificate row gives two bases and digit positions. Their intervals overlap at the current integer. The checker verifies both digits, advances to the smaller of the two exclusive endpoints, and repeats. A row marked 0 is a singleton on which the checker evaluates every base from 2 through $k+1$ directly.

Starting at 2, **217,353 consecutive certificate rows** pass the requested upper endpoint. The 33 singleton rows yield the two catalogue lists. [Certificate](cover-1000.txt.gz) · [Verified lists and digest](verified-1000.json)

The search uses the base-dependent jumps described by David A. Corneth for A337536, modified to keep two simultaneous witnesses. In the small residual cases, if $b>\lfloor\sqrt{k}\rfloor+1$, the expansion has at most two digits, and its leading digit is less than $b-1$. Such a base qualifies exactly when $b$ divides $k+1$. This observation accelerates the generator. The verifier independently checks every singleton in all bases and requires only the elementary interval argument for ordinary rows.

## Reproduction

Python 3.11 or newer and its standard library suffice. The first command verifies the supplied evidence independently of how it was generated. The second reconstructs all rows from scratch.

```sh
python verify.py 1000
python cover.py 1000 64
```

The SHA-256 in the results file is computed over the uncompressed ASCII rows with LF line endings. Regenerated gzip headers can contain different timestamps.
