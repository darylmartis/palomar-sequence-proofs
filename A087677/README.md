# Stopping times for the variable multiplier n/3

Daryl Martis, AI-assisted, December 6, 2026

Start at $b_0=n/3$ and iterate $b_{j+1}=(n/3)\lfloor b_j\rfloor$, as in [OEIS A087676](https://oeis.org/A087676) and [A087677](https://oeis.org/A087677). Write $T(n)$ for the first index at which the orbit is integral, with $T(n)=\infty$ if it never is. All counts below include time zero. The conjecture that every integer $n\ge6$ has finite stopping time remains open.

**Theorem.** For every $k\ge0$, the condition $T(n)\ge k$ is periodic modulo $3^k$. In each full block of that length it holds exactly $2^k$ times. Consequently the natural density of $T(n)=k$ is $2^k/3^{k+1}$, and that of $T(n)=\infty$ is zero. More quantitatively, there are at most $2^k$ exceptional integers in $[0,3^k)$.

**Proof.** Put $B_j(n)=3b_j$. These are integers, with $B_0(n)=n$ and $B_{j+1}(n)=n\lfloor B_j(n)/3\rfloor$. The orbit hits at time $j$ precisely when $B_j(n)\equiv0\pmod3$.

For all nonnegative integers $j,s,n,t$, there is a nonnegative integer $u$ such that

$$B_j(n+3^{s+j}t)=B_j(n)+3^s(n^j t+3u).$$

At $j=0$ take $u=0$. For the induction step set $m=n+3^{s+j+1}t$ and apply the formula at $(j,s+1)$. Dividing by three and taking floors gives

$$\lfloor B_j(m)/3\rfloor=\lfloor B_j(n)/3\rfloor+3^s(n^j t+3u).$$

Multiply by $m$. The new witness is $nu+3^j t\lfloor B_j(m)/3\rfloor$, proving the formula at $(j+1,s)$.

Now fix a residue $n$ surviving the first $k$ tests. Its three lifts are $n+3^k t$ with $t=0,1,2$. Earlier tests are unchanged by the formula with $s=k-j>0$. At time $k$, their numerators modulo three are $B_k(n)+n^k t$. When $k>0$, survival of the initial test gives $3\nmid n$. When $k=0$, the coefficient is $n^0=1$. In either case exactly one lift hits and two survive. The single residue modulo one starts the induction. Subtracting successive survival densities gives the exact stopping-time density. The exceptional set is contained in every survival set, whose densities $(2/3)^k$ tend to zero.

**Verification and context.** The accompanying [Lean proof](Stopping.lean) checks periodicity and the all-depth count with the standard library in Lean 4.33.1. The density conclusions above follow from those finite counts. The [Left to Solve reduction by PieLord757](https://github.com/lefttosolve2/open-math-agents/pull/53863) gives the 64 surviving residues modulo 729. The theorem recovers this case and supplies the count at every depth. [Lagarias and Sloane](https://arxiv.org/abs/math/0309389) study related approximate multiplication with a fixed rational multiplier. Here the starting value and the multiplier both vary with $n$.
