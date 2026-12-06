"""Exhaustive interval certificate for OEIS A394750. Python 3, NumPy and python-flint."""
import argparse
import ctypes
import json
import math
import os
from functools import cache
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx, fmpz

ctx.prec = 112
HERE = Path(__file__).resolve().parent
Q, GRID = 2**40, 8192
CLAIM = [1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,
         169933,211999,249439,321889,328063,349513,501229,752293,1354363]


def floor(x):
    return int(x.lower().floor().unique_fmpz())


def ceil(x):
    return int(x.upper().ceil().unique_fmpz())


def primes(n):
    sieve = bytearray(b'\x01')*(n+1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, math.isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]


def kronecker(d, m):
    low = m & -m
    sign = (-1)**(low.bit_length()-1)
    return sign * int(fmpz(d).jacobi(m//low))


@cache
def correction(p, sign):
    if sign == 1:
        return (1-arb(1)/(p-1)**2).log()
    return (1+arb(1)/(p*p-1)).log()


def lift_ratio(d, f, small_primes):
    factor = Fraction(1)
    for p in small_primes:
        if p*p > f: break
        if f % p == 0:
            factor *= Fraction(p-1, p-1-kronecker(d,p))
            while f % p == 0: f //= p
    if f>1:
        factor *= Fraction(f-1, f-1-kronecker(d,f))
    return factor


def roots(maxD, plist):
    # For each D=8i+5, strip every square dividing D. The conductor is squarefree.
    freqs = np.ones((maxD-5)//8+1, dtype=np.int64)
    for p in plist:
        if p==2: continue
        power=p*p
        while power<=maxD:
            start=(-5*pow(8,-1,power))%power
            freqs[start::power] *= p
            power *= p*p
    return freqs


def kernel_tables():
    arrays = [np.zeros(6*GRID+2,dtype=np.int64) for _ in range(4)]
    pi = arb.pi()
    vals = [pi.sqrt(),pi]
    for i in range(1,len(arrays[0])):
        x=arb(i)/GRID
        a=(vals[0]*x).erfc()*Q
        b=(vals[1]*x*x).expint(1)*Q
        arrays[0][i],arrays[1][i]=max(0,floor(a)),ceil(a)
        arrays[2][i],arrays[3][i]=max(0,floor(b)),ceil(b)
    return arrays


def l_bounds(maxD):
    count=(maxD-5)//8+1
    stride=4*(math.isqrt(maxD)+1)+1
    assert math.isqrt(maxD)+1 < GRID and stride*GRID < 2**31
    dll=ctypes.CDLL(str(HERE/('bounds.dll' if os.name=='nt' else 'bounds.so')))
    intp,ptr=ctypes.c_int,ctypes.c_void_p
    dll.characters.argtypes=[intp,ptr]
    dll.bounds.argtypes=[intp,intp,intp]+[ptr]*7
    dll.characters.restype=dll.bounds.restype=None
    tab=np.empty((stride,stride),dtype=np.int8)
    dll.characters(stride,tab.ctypes.data)
    vals=kernel_tables()
    lo,hi=np.empty(count,dtype=np.int64),np.empty(count,dtype=np.int64)
    dll.bounds(maxD,GRID,stride,tab.ctypes.data,*(x.ctypes.data for x in vals),lo.ctypes.data,hi.ctypes.data)
    assert np.all(lo<=hi)
    return lo,hi


def log_bounds(count, P):
    tail=(Q+P-3)//(P-2)
    low=np.full(count,-tail,dtype=np.int64)
    high=np.full(count,tail,dtype=np.int64)
    for p in primes(P)[1:]:
        symbols=[kronecker((8*i+5)%p,p) for i in range(p)]
        for out, rounding in ((low,floor),(high,ceil)):
            values={s:rounding(Q*correction(p,s)) for s in (-1,1)}
            values[0]=0
            row=np.array([values[s] for s in symbols],dtype=np.int64)
            n=len(out)//p*p
            out[:n].reshape(-1,p)[:] += row
            out[n:] += row[:len(out)-n]
    return low,high


@cache
def tight_l(d):
    # Split the completed real quadratic L-function's theta integral at t=1.
    rt=arb(d).sqrt(); root_pi=arb.pi().sqrt()
    acc=arb(0,arb(1)/Q)
    for m in range(1,4*(math.isqrt(d)+1)+1):
        ch=kronecker(d,m)
        if ch:
            y=root_pi*m/rt
            acc += ch*(y.erfc()/m + (y*y).expint(1)/rt)
    assert acc>0
    return acc


@cache
def tight(d,P):
    v=arb(0,arb(1)/(P-2))
    for p in primes(P)[1:]:
        ch=kronecker(d,p)
        if ch:v+=correction(p,ch)
    return arb(4)/3*v.exp()/tight_l(d)


def verify(last, P=1000):
    ds=4*last+1
    expected=[k for k in CLAIM if k<=last]
    small=primes(math.isqrt(ds))
    fs=roots(ds,small)
    print('Building rigorous L(1) enclosures',flush=True)
    ll,lh=l_bounds(ds)
    print('Bounding Euler-product corrections',flush=True)
    cl,ch=log_bounds(len(fs),P)
    def key(k):
        f=int(fs[(k-1)//2]);d=(4*k+1)//(f*f)
        return d,lift_ratio(d,f,small) if f!=1 else Fraction(1)
    def refined(k,prec):
        d,r=key(k)
        return tight(d,prec)*r.numerator/r.denominator
    precision=5000
    rec={k:refined(k,precision) for k in expected}
    print('Candidate constants',[(k,str(rec[k])[:25]) for k in expected],flush=True)
    for i in range(1,len(expected)):
        u,v=expected[i-1:i+1]
        for higher in (30000,200000,1000000):
            if rec[u] < rec[v]: break
            rec[u],rec[v]=refined(u,higher),refined(v,higher)
        if not rec[u] < rec[v]:
            raise ArithmeticError(('adjacent candidates',u,v,str(rec[u]),str(rec[v])))
    # Stage 1 uses outward upper bounds in one complete sequential scan.
    record=expected[0]; next_i=1;ambiguous=0;ties=0
    report=[]
    for k in range(3,last+1,2):
        if next_i<len(expected) and k==expected[next_i]:
            record=k;next_i+=1;continue
        d,r=key(k);ix=(d-5)//8
        if d==key(record)[0]:
            assert r<=key(record)[1], (k,record,'larger rational multiple')
            ties+=r==key(record)[1]
            continue
        # A positive lower bound for L(1) is needed for an upper bound on C.
        if ll[ix]>0:
            upper=arb(4)*Q*r.numerator*(arb(int(ch[ix]))/Q).exp()/(3*int(ll[ix])*r.denominator)
            if upper<rec[record]: continue
        ambiguous+=1
        for pmax in (precision,30000,200000,1000000):
            left,right=refined(k,pmax),refined(record,pmax)
            if left<right: break
            if left>right: raise ValueError(('unexpected record',k,record,str(left),str(right)))
        else:raise ArithmeticError(('undecided',k,record,str(left),str(right)))
        report.append([k,record,pmax])
    result={'last':last,'records':expected,'candidate_intervals':{k:str(rec[k]) for k in expected},
            'refinements':report,'equalities_with_incumbent':ties,'odd_indices_checked':(last+1)//2}
    print(json.dumps(result),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--last',type=int,default=1354363)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    if args.last<1 or args.last%2==0 or args.last>CLAIM[-1]:p.error('choose a positive odd endpoint up to 1354363')
    result=verify(args.last)
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
