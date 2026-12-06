"""Independent Abel-smoothed Dirichlet series and finite Fourier correction."""
import json
import math
import sys
from pathlib import Path
from flint import arb, ctx, fmpz
from verify import primes

ctx.prec=112


def check(k):
    d=4*k+1
    factors=fmpz(d).factor()
    assert d%8==5 and all(v==1 and p.is_prime() for p,v in factors)
    assert math.prod(int(p) for p,v in factors)==d
    rt=arb(d).sqrt()
    t=1/(6*rt)
    decay=(-t).exp()
    nmax=72*(math.isqrt(d)+1)
    hmax=400_000 if d==4047101453 else 2_000_000
    assert 2*hmax<d
    w=arb(1)
    ls=arb(0)
    modulus=fmpz(d)
    for n in range(1,nmax+1):
        w*=decay
        chi=fmpz(n).jacobi(modulus)
        if chi:ls+=chi*w/n
    tail1=(-t*nmax).exp()/(nmax*t)
    sh=(t/2).sinh()**2
    total=arb(0)
    theta=arb.pi()/d
    for h in range(1,hmax+1):
        chi=fmpz(h).jacobi(modulus)
        if chi:total+=chi*(sh/(theta*h).sin()**2).log1p()
    tail2=d*d*sh/(4*rt*hmax)
    ls+=total/rt+arb(0,tail1+tail2)
    assert ls>0
    cap=30_000
    factor=arb(1)
    for p in primes(cap)[1:]:
        c=int(fmpz(d).jacobi(p))
        factor*=(1-arb(c)/(p-1))/(1-arb(c)/p)
    value=4*factor*arb(0,arb(1)/(cap-2)).exp()/(3*ls)
    return dict(k=k,method="Abel smoothing and finite Fourier inversion",nmax=nmax,hmax=hmax,
                L=str(ls),tail1=str(tail1),tail2=str(tail2),constant=str(value),
                beats_previous_upper=bool(value>arb("8.66104")))


if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        result=check(k)
        print(json.dumps(result),flush=True)
        Path(__file__).with_name(f"abel-{k}.json").write_text(json.dumps(result,indent=2)+"\n")
