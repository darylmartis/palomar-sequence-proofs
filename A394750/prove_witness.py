"""Rigorous individual Hardy–Littlewood constants for prospective challengers."""
import json
import math
import sys
from pathlib import Path
from flint import fmpz
from verify import lift_ratio, primes, tight


def certificate(k):
    D=4*k+1
    factors=[(int(p),int(v)) for p,v in fmpz(D).factor()]
    assert math.prod(p**v for p,v in factors)==D
    assert all(fmpz(p).is_prime() for p,v in factors)
    f=math.prod(p**(v//2) for p,v in factors);d=D//(f*f)
    ratio=lift_ratio(d,f,primes(math.isqrt(f)+1)) if f!=1 else 1
    value=tight(d,30000)*ratio.numerator/ratio.denominator
    return dict(k=k,D=D,factors=factors,primitive=d,scale=f,interval=str(value),
                lower=float(value.lower()),upper=float(value.upper()))


if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        result=certificate(k)
        print(json.dumps(result),flush=True)
        Path(__file__).with_name(f"witness-{k}.json").write_text(json.dumps(result,indent=2)+"\n")
