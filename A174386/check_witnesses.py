"""Check geometric witnesses directly from vertices with exact integers."""
import json
from itertools import combinations
from math import isqrt
from pathlib import Path


def project(tri, axis):
    values=[x*axis[0]+y*axis[1] for x,y in tri]
    return min(values),max(values)


def separated(a,b):
    for tri in (a,b):
        for p,q in zip(tri,tri[1:]+tri[:1]):
            axis=(p[1]-q[1],q[0]-p[0])
            a0,a1=project(a,axis); b0,b1=project(b,axis)
            if a1<=b0 or b1<=a0: return True
    return False


def check(r):
    area=r["minimum"]; side=r["grid_side"]
    assert side>0 and side*side in (area,2*area)
    scale=side*side//area
    seen=set();triangles=[]
    for twice_area,tri in r["witness"]:
        assert twice_area>0 and twice_area not in seen
        seen.add(twice_area)
        assert isqrt(twice_area)**2==twice_area or twice_area==2*isqrt(twice_area//2)**2
        assert all(0<=x<=side and 0<=y<=side for x,y in tri)
        sq=sorted((p[0]-q[0])**2+(p[1]-q[1])**2 for p,q in combinations(tri,2))
        assert sq==[scale*twice_area,scale*twice_area,2*scale*twice_area]
        triangles.append(tri)
    assert len(seen)==r["order"] and sum(seen)==2*area
    assert all(separated(a,b) for a,b in combinations(triangles,2))
    # A finite union of closed triangles is closed. Containment, disjoint
    # interiors and total area imply coverage of the entire closed square.


if __name__=="__main__":
    folder=Path(__file__).resolve().parent
    files=sorted(folder.glob("*order-*.json"))
    for f in files:check(json.loads(f.read_text()))
    assert files
    print("Verified",len(files),"geometric witnesses.")
