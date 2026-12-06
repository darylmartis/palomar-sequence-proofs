"""Independent segmented prime sieve for the grouped-rank certificate."""
import json
import math
from pathlib import Path
import numpy as np


def verify(result):
    counts=result["prime_counts"]
    limit=counts[-1][0]
    base=np.ones(math.isqrt(limit)+1,dtype=np.bool_)
    base[:2]=False
    for p in range(2,math.isqrt(len(base)-1)+1):
        if base[p]:
            base[p*p::p]=False
    odd_primes=np.flatnonzero(base)[1:].tolist()
    total=0
    cursor=0
    stop=(limit+1)//2
    for left in range(0,stop,4_000_000):
        right=min(left+4_000_000,stop)
        ok=np.ones(right-left,dtype=np.bool_)
        if left==0:
            ok[0]=False
        for p in odd_primes:
            if p*p>2*right-1:
                break
            first=max(p*p,((2*left+p)//p)*p)
            if first%2==0:
                first+=p
            ok[first//2-left::p]=False
        prev=0
        while cursor<len(counts) and (counts[cursor][0]+1)//2<=right:
            x,rank=counts[cursor]
            pos=(x+1)//2-left
            total+=int(np.count_nonzero(ok[prev:pos]))
            assert total+(x>=2)==rank,(x,rank,total)
            prev=pos
            cursor+=1
        total+=int(np.count_nonzero(ok[prev:]))
    assert cursor==len(counts)
    rows=result["bounds"]
    assert rows[0][0]==result["start"] and rows[-1][0]==result["end"]
    for (x,l,u),(y,ll,uu) in zip(rows,rows[1:]):
        assert x<y and 7*uu<x and y<11*l
    print("Independent sieve verified",cursor,"prime counts and",len(rows)-1,"intervals.",flush=True)


if __name__=="__main__":
    verify(json.loads(Path(__file__).with_name("extension-result.json").read_text()))
