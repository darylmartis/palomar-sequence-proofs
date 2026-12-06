"""Certify consecutive zero terms by intersecting rotated open gaps."""
import json
from pathlib import Path
import sys
from check import log_lower, PREC

HERE=Path(__file__).parent


def intersect(A,B):
    i=j=0
    result=[]
    while i<len(A) and j<len(B):
        a,b=A[i]
        u,v=B[j]
        lo,hi=max(a,u),min(b,v)
        if lo<hi:
            result.append((lo,hi))
        if b<=v:
            i+=1
        if v<=b:
            j+=1
    return result


def preimage(intervals,low,high):
    # For (4/3)x in the basic circle use inverse scale 3/4.
    # For (4/9)x in the basic circle use 9/4. Round open gaps inward.
    out=[]
    for m in (3,9):
        for a,b in intervals:
            l=max(low,(a*m+3)//4)
            r=min(high,b*m//4)
            if l<r:
                out.append((l,r))
    return sorted(out)


if __name__=="__main__":
    data=json.loads((HERE/sys.argv[1]).read_text())
    s=data["scale"]
    g=data["gaps"]
    runs=g
    k=1
    results=[]
    while runs:
        mass=sum(log_lower(a,b) for a,b in runs)
        # 1.098613 > log(3); see the series bound in check.py.
        minimum=mass*10**6*10**9//(PREC*1098613)
        longest=max(runs,key=lambda h:(h[1]-h[0])/h[0])
        results.append(dict(length=k,gaps=len(runs),frequency_lower_billionths=minimum,interval=longest))
        print(k,len(runs),minimum,longest,flush=True)
        runs=intersect(g,preimage(runs,3*s//4,9*s//4))
        k+=1
    (HERE/"runs.json").write_text(json.dumps(results,indent=2)+"\n")
