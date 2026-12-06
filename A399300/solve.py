"""Find the first even N attaining each requested Goldbach-prime position."""
import json
import os
import sys
from pathlib import Path
from ctypes import CDLL,POINTER,c_uint,c_int,c_uint64
from flint import fmpz
from wheel import primes,wheel

HERE=Path(__file__).resolve().parent
TARGETS=[3,5,11,13,17,23,29,37,41,43,47,53,59,61,67,73,79,83,89,97,101,107]
lib=CDLL(str(HERE/("filter.dll" if os.name=="nt" else "filter.so")))
lib.survivors.argtypes=[c_uint64,c_uint,c_uint,c_uint,c_int,POINTER(c_uint),c_uint,POINTER(c_uint),c_uint,POINTER(c_uint64)]
lib.survivors.restype=c_uint


def solve(k,limit):
    target=TARGETS[k-1]
    ps,step,rows=wheel(k,target)
    small=[p for p in primes(251) if p>19]
    qvec=(c_uint*len(ps))(*ps)
    svec=(c_uint*len(small))(*small)
    cand=(c_uint64*65536)()
    def prefix(n):
        return [p for p in ps if 2*p<=n and fmpz(n-p).is_prime()]
    def qualifies(n):
        vals=prefix(n)
        return len(vals)==k and vals[-1]==target
    start=target+small[-1]+2
    for n in range(6,start,2):
        if qualifies(n):
            return dict(k=k,target=target,N=n,prefix=prefix(n))
    blocks=[]
    for endpoint in [10**8,2*10**9,10**10,10**11,5*10**11]+list(range(10**12,limit+5*10**11,5*10**11)):
        if start>limit:break
        end=min(limit,endpoint)
        if end<start:continue
        hit=None
        total=0
        for r,mask in rows:
            first=start+(r-start)%step
            upper=min(end,hit or end)
            while first<=upper:
                length=min(65536,(upper-first)//step+1)
                num=lib.survivors(first,length,step,mask,k,qvec,len(ps),svec,len(small),cand)
                assert num<=length
                for n in cand[:num]:
                    total+=1
                    if qualifies(n):
                        hit=n
                        break
                if hit is not None and hit<=first+(length-1)*step:break
                first+=length*step
        blocks.append([start,end,total])
        print(k,"covered",hit or end,"hit",hit,"screened",total,flush=True)
        if hit:
            return dict(k=k,target=target,N=hit,prefix=prefix(hit),wheel=step,classes=len(rows),blocks=blocks)
        start=end+1
    return dict(k=k,target=target,excluded=limit,wheel=step,classes=len(rows),blocks=blocks)


if __name__=="__main__":
    limit=int(sys.argv[1])
    for k in map(int,sys.argv[2:]):
        r=solve(k,limit)
        (HERE/f"result-{k}.json").write_text(json.dumps(r,indent=2)+"\n")
