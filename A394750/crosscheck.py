"""Independent finite Fourier sum for L(1) at the two newly confirmed records."""
import json
from pathlib import Path
from flint import arb
from verify import ceil, correction, floor, kronecker, primes, tight_l


def fourier(d, factors):
    assert d == __import__('math').prod(factors) and d % 8 == 5
    # Quadratic reciprocity gives (d/a)=(a/d). All factors are distinct primes.
    # The reduced residues form a nontrivial even character, so symmetry halves the sum.
    tables = []
    for p in factors:
        assert p in primes(p)
        squares = {a*a % p for a in range(1,p)}
        tables.append([0 if a==0 else 1 if a in squares else -1 for a in range(p)])
    total = arb(0)
    for a in range(1,(d+1)//2):
        sign=1
        for p,table in zip(factors,tables):
            sign *= table[a%p]
        if sign:
            total += sign * (2*(arb(a)/d).sin_pi()).log()
    return -2*total/arb(d).sqrt()


if __name__=='__main__':
    out={}
    cutoff=200000
    for k,factors in [(752293,[37,167,487]),(1354363,[41,229,577])]:
        d=4*k+1
        ell=fourier(d,factors)
        other=tight_l(d)
        assert ell.overlaps(other) and ell>0
        logprod=arb(0,arb(1)/(cutoff-2))
        for p in primes(cutoff)[1:]:
            ch=kronecker(d,p)
            if ch:logprod+=correction(p,ch)
        constant=(arb(4)/3)*logprod.exp()/ell
        scale=10**8
        out[k]={'conductor':d,'L1_Fourier':str(ell),'L1_theta':str(other),
                'C_interval_numerators':[floor(scale*constant),ceil(scale*constant)],'denominator':scale}
        print(k,out[k],flush=True)
    Path(__file__).with_name('crosscheck.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
