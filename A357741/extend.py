"""Extend the semiprime exclusion past the previous 3.2993e19 endpoint."""
from bisect import bisect_left
from ctypes import CDLL,c_uint64
from itertools import pairwise
import json
import math
import os
from pathlib import Path
from flint import arb,ctx

ctx.prec=100
HERE=Path(__file__).resolve().parent
lib=CDLL(str(HERE/("low.dll" if os.name=="nt" else "low.so")))
lib.init()
lib.prime_count.argtypes=[c_uint64]
lib.prime_count.restype=c_uint64
START=32_993_375_328_639_600_570
END=42*10**18


def endpoints(start,end,denom):
    result=[start]
    while result[-1]<end:
        result.append(min(end,result[-1]+max(1,result[-1]//denom)))
    return result


def solve(start=START,end=END,group=1024):
    ends=endpoints(1,math.isqrt(end),group)
    assert ends[-1]<=10**12
    ranks={t:lib.prime_count(t) for t in ends}
    last=None
    rows=[]
    x=start
    while True:
        root=math.isqrt(x)
        if root not in ranks:
            ranks[root]=lib.prime_count(root)
        k=bisect_left(ends,root)
        r=ranks[root]
        lower=upper=-r*(r-1)//2
        for a,b in pairwise(ends[:k]+[root]):
            n=ranks[b]-ranks[a]
            if n==0:
                continue
            lo,hi=x//b,x//(a+1)
            assert lo>=88789
            z=1/arb(lo).log()
            v=lo*z*(1+z+2*z*z)
            w=arb(hi)/(arb(hi).log()-arb(11)/10)
            lower+=n*int(v.lower().floor().unique_fmpz())
            upper+=n*int(w.upper().ceil().unique_fmpz())
        if last:
            assert 7*upper<last[0] and x<11*last[1], (x,last,lower,upper)
        last=(x,lower,upper)
        rows.append(last)
        if x==end:
            break
        next_x=min(end,x+x//100,(x+11*lower)//2)
        assert next_x>x
        x=next_x
    return dict(start=start,end=end,intervals=len(rows)-1,group_denominator=group,
                bounds=rows,prime_counts=sorted(ranks.items()))


if __name__=="__main__":
    result=solve()
    (HERE/"extension-result.json").write_text(json.dumps(result)+"\n")
    print("Certified through",result["end"],"using",result["intervals"],"intervals",flush=True)
