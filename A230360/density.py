"""Outer cover of the possible ratios of ternary and quaternary mantissas."""
import heapq
import json
from fractions import Fraction
from math import log
from pathlib import Path
import sys

HERE = Path(__file__).parent
SCALE = 1 << 42


def prefixes(base, depth):
    words = [1]
    for _ in range(depth):
        words = [base*u+d for u in words for d in (0,1)]
    return words


def gaps(i, j):
    # Fixed-point endpoints are rounded outward before merging.
    scale = SCALE * 4**i
    unit = 3**j
    us, vs = prefixes(4,i), prefixes(3,j)
    def row(u):
        a = unit*(3*u+1)
        b = 2*unit*u
        for v in vs:
            yield (3*v*scale//a, ((2*v+1)*scale+b-1)//b)
    frontier = heapq.merge(*(row(u) for u in us))
    right=3*SCALE//4
    result=[]
    for lo,hi in frontier:
        if lo>right:
            result.append((right,lo))
        if hi>right:
            right=hi
    assert right==3*SCALE//2
    result.append((right,9*SCALE//4))
    return result


if __name__=="__main__":
    i,j=map(int,sys.argv[1:])
    holes=gaps(i,j)
    density=sum(log(b/a) for a,b in holes)/log(3)
    print(i,j,len(holes),density,flush=True)
    (HERE/f"gaps-{i}-{j}.json").write_text(json.dumps(dict(depth4=i,depth3=j,scale=SCALE,gaps=holes))+"\n")
