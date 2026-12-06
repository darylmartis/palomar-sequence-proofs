# The next A394750 record must exceed ten million

Daryl Martis · AI-assisted verification · 6 December 2026

For every integer $k$ with $1,354,363<k\le10,000,000$, the Hardy–Littlewood constant of $x^2+x-k$ is at most the constant at $k=1,354,363$. In particular, if the sequence has a 25th term, it exceeds ten million.

The calculation replays the [interval proof](README.md) from one through 9,999,999 and uses the zero factor at the prime two for the even endpoint. It covers five million odd inputs, records 193 refined comparisons across the whole run, and handles one exact tie symbolically. It finds the same 24 record indices as the shorter verification. Hugo Pfoertner proposed the last two record indices in [OEIS A394750](https://oeis.org/A394750).

The only larger numerical limits in the fixed-point procedure are the conductor bound $d\le39,999,997$, the cutoffs $4(\lfloor\sqrt d\rfloor+1)\le25,300$, and the character-table stride at most 25,301. The grid size remains 8,192, strictly greater than $\lfloor\sqrt d\rfloor+1$. Grid-index products stay below $2^{31}$, and $25,300\cdot32\cdot2^{40}<2^{63}$ bounds every signed accumulation. The analytic tail and all outward rounding rules are unchanged.

After building the shared library as described in the interval proof, run `python extend.py`. It writes [extended-result.json](extended-result.json) with all the records and the comparisons requiring refinement.
