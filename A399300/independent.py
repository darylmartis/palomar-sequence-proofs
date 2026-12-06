"""Independent fixed-tuple verification of the least sums for n=11,12,13."""
import json
import sys
from itertools import combinations
from math import isqrt
from pathlib import Path
import numpy as np

HERE=Path(__file__).parent


def prime_table(limit):
    table=np.ones(limit+1,dtype=bool)
    table[:2]=False
    for p in range(2,isqrt(limit)+1):
        if table[p]:table[p*p::p]=False
    return np.flatnonzero(table)


def probably_prime(n):
    if n<2 or n%2==0:return n==2
    d=n-1
    s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5):
        if n==a:return True
        v=pow(a,d,n)
        if v in (1,n-1):continue
        for _ in range(s-1):
            v=v*v%n
            if v==n-1:break
        else:return False
    return True


def verify(k):
    record=json.loads((HERE/f"result-{k}.json").read_text())
    end,q=record["N"],record["target"]
    ps=prime_table(isqrt(end)+1)
    def primerange(a,b):
        return ps[np.searchsorted(ps,a):np.searchsorted(ps,b)].tolist()
    def isprime(n):
        if n<2:return False
        trial=ps[:np.searchsorted(ps,isqrt(n),side="right")]
        return not np.any(n%trial==0)
    pool=primerange(3,q+1)
    test_primes=primerange(2,k+1)
    tuples=[sub+(q,) for sub in combinations(pool[:-1],k-1)
            if all(len({s%p for s in sub+(q,)})<p for p in test_primes)]
    def match(n):
        return [s for s in pool if 2*s<=n and isprime(n-s)]
    cutoff=1000
    assert not any(len(t)==k and t[-1]==q for n in range(6,cutoff+1,2) if (t:=match(n)))
    first=None
    screened=0
    for shifts in tuples:
        m,rs=1,[0]
        for p in primerange(2,24):
            residues=set(range(p))-{s%p for s in shifts}
            if p==2:residues={0}
            inv=pow(m,-1,p)
            rs=[r+m*((a-r)*inv%p) for r in rs for a in residues]
            m*=p
        sieving=list(primerange(29,128))
        data=[(p,pow(m,-1,p),{s%p for s in shifts}) for p in sieving]
        for r in rs:
            lo=(cutoff-r)//m+1
            hi=(end-r)//m
            for base in range(lo,hi+1,1_000_000):
                size=min(1_000_000,hi-base+1)
                allowed=np.ones(size,dtype=bool)
                for p,inv,bad in data:
                    for a in bad:
                        offset=((a-r)*inv-base)%p
                        allowed[offset::p]=False
                for j in np.flatnonzero(allowed):
                    n=r+(base+int(j))*m
                    screened+=1
                    if all(probably_prime(n-s) for s in shifts):
                        full=match(n)
                        if len(full)==k and full[-1]==q:
                            first=n if first is None else min(first,n)
    assert first==end
    out=dict(k=k,least=first,admissible_prefixes=[list(s) for s in tuples],screened=screened)
    (HERE/f"independent-{k}.json").write_text(json.dumps(out,indent=2)+"\n")
    print("Independently checked",k,first,screened,flush=True)


if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        verify(k)
