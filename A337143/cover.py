"""Certified exclusions for numbers having a maximal digit in just two or three bases."""
from bisect import bisect_right
from functools import lru_cache
import gzip
import json
from math import isqrt
from pathlib import Path
import sys

HERE=Path(__file__).parent


def cover(power10,cap):
    target=10**power10
    @lru_cache(maxsize=256)
    def powers(b):
        a=[1]
        while a[-1]<=target//b:
            a.append(a[-1]*b)
        return a

    def digit_interval(x,b,needed):
        ps=powers(b)
        r=x
        for e in range(bisect_right(ps,x)-1,-1,-1):
            p=ps[e]
            if p<=needed:
                break
            d,r=divmod(r,p)
            if d==b-1:
                return p-r,e
        return 0,0

    x=2
    exceptions=[]
    visits=0
    levels=1
    with gzip.open(HERE/f"cover-{power10}.txt.gz","wt",encoding="ascii",newline="\n") as stream:
        while x<=target:
            first=second=(0,0,0)
            for b in range(3,min(x,cap)+1):
                step,e=digit_interval(x,b,second[0])
                row=(step,b,e)
                if step and row>first:
                    first,second=row,first
                elif step and row>second:
                    second=row
            if not second[0] and x>cap:
                # An actual exception is possible. Look for two further bases.
                # Only the known small residuals should ever reach the full scan.
                end=min(x,isqrt(x)+1) if x<10**6 else 4096
                extra=set(range(cap+1,end+1))
                if x<10**6:
                    for z in range(2,isqrt(x+1)+1):
                        if (x+1)%z==0:
                            extra.update(b for b in (z,(x+1)//z) if cap<b<=x)
                for b in sorted(extra):
                    q=x
                    e=0
                    step=0
                    while q:
                        q,d=divmod(q,b)
                        if d==b-1:
                            step=b**e-x%(b**e)
                            break
                        e+=1
                    if step:
                        if first[0]:
                            if step>first[0]:
                                first,second=(step,b,e),first
                            else:
                                second=(step,b,e)
                            break
                        first=(step,b,e)
            if second[0]:
                stream.write(f"{first[1]} {first[2]} {second[1]} {second[2]}\n")
                x+=second[0]
            else:
                if x>=10**6:
                    raise ValueError(f"Unresolved integer {x}")
                exceptions.append(x)
                stream.write("0\n")
                x+=1
            visits+=1
            if x>=10**(levels+20):
                levels+=20
                print("Covered decimal exponent",levels-1,"in",visits,"steps",flush=True)
    result=dict(power10=power10,cap=cap,rows=visits,exceptions=exceptions)
    (HERE/f"cover-{power10}.json").write_text(json.dumps(result)+"\n")
    print("Complete",power10,visits,len(exceptions),flush=True)


if __name__=="__main__":
    cover(*map(int,sys.argv[1:]))
