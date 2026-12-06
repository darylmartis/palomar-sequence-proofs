"""Exact dissection search in a square of side L on the integer grid."""
import argparse
import itertools
import json
import math
from pathlib import Path

HERE=Path(__file__).resolve().parent
KNOWN={7:49,8:98,9:121,10:196,11:128,12:196,13:289,14:242,15:441,16:441,
       17:484,18:722,19:722,20:1024,21:1156,22:1225}
CENTERS=[(3,1),(5,3),(3,5),(1,3)]


def shapes(side, area, diagonal):
    # area here equals twice the physical area. Grid scale is 1 or sqrt(2).
    if (s:=math.isqrt(area))**2==area:
        axis=not diagonal
        length=s
    else:
        s=math.isqrt(area//2)
        axis=diagonal
        length=2*s if diagonal else s
    u,v=((length,0),(0,length)) if axis else ((length,length),(-length,length))
    output=[]
    for _ in range(4):
        dx=min(0,u[0],v[0]);dy=min(0,u[1],v[1])
        a=(-dx,-dy)
        b=(u[0]-dx,u[1]-dy); c=(v[0]-dx,v[1]-dy)
        w=max(a[0],b[0],c[0]);h=max(a[1],b[1],c[1])
        if w<=side and h<=side:
            vertices=[a,b,c]
            edges=list(zip(vertices,vertices[1:]+vertices[:1]))
            mask=0
            for y in range(h):
                for x in range(w):
                    for t,(ox,oy) in enumerate(CENTERS):
                        px,py=6*x+ox,6*y+oy
                        if all((q[0]-p[0])*(py-6*p[1])>(q[1]-p[1])*(px-6*p[0]) for p,q in edges):
                            mask|=1<<(4*(y*side+x)+t)
            assert mask.bit_count()==area*(4 if diagonal else 2)
            output.append((mask,w,h,vertices))
        u,v=(-u[1],u[0]),(-v[1],v[0])
    return output


def size_sets(values, count, total):
    def walk(last,k,r,chosen):
        if k==0:
            if r==0: yield tuple(chosen)
            return
        if last<k or sum(values[:k])>r or sum(values[last-k:last])<r: return
        for i in range(last-1,k-2,-1):
            if values[i]<=r:
                yield from walk(i,k-1,r-values[i],chosen+[values[i]])
    yield from walk(len(values),count,total,[])


class Board:
    def __init__(self, area):
        l=math.isqrt(area)
        self.diagonal=l*l!=area
        self.side=2*math.isqrt(area//2) if self.diagonal else l
        assert self.side**2 == area*(2 if self.diagonal else 1)
        self.full=(1<<(4*self.side**2))-1
        choices={q*m*m for m in range(1,self.side+1) for q in (1,2) if q*m*m<=2*area}
        self.shapes={v:a for v in sorted(choices) if (a:=shapes(self.side,v,self.diagonal))}

    def pack(self,sizes):
        shapes_=[]
        for i,v in enumerate(sizes):
            for mask,w,h,vs in self.shapes[v]:
                first=(mask&-mask).bit_length()-1
                first_cell=first//4
                shapes_.append((1<<i,v,mask,first%4,first_cell%self.side,first_cell//self.side,w,h,vs))
        by_type=[[p for p in shapes_ if p[3]==t] for t in range(4)]
        def visit(empty, left):
            if not left:return [] if not empty else None
            idx=(empty&-empty).bit_length()-1
            cell=idx//4
            xx,yy=cell%self.side,cell//self.side
            for bit,v,m,_,x0,y0,w,h,vs in by_type[idx%4]:
                if not left&bit:continue
                x,y=xx-x0,yy-y0
                if x<0 or y<0 or x+w>self.side or y+h>self.side:continue
                placed=m<<(4*(y*self.side+x))
                if placed&empty!=placed:continue
                child=visit(empty^placed,left^bit)
                if child is not None:
                    return [[v,[[x+a,y+b] for a,b in vs]]]+child
            return None
        return visit(self.full,(1<<len(sizes))-1)


def solve(n):
    proposed=KNOWN[n];scans=[]
    possible=sorted({m*m*q for q in (1,2) for m in range(1,math.isqrt(proposed)+1)
                     if m*m*q<=proposed})
    min_area=sum(sorted({m*m*q for m in range(1,n+1) for q in (1,2)})[:n])
    for area in possible:
        if 2*area<min_area:continue
        b=Board(area);copies=0
        for sizes in size_sets(list(b.shapes),n,2*area):
            copies+=1
            result=b.pack(sizes)
            if result is not None:
                scans.append([area,copies])
                return dict(order=n,minimum=area,grid_side=b.side,scans=scans,witness=result)
        scans.append([area,copies])
    raise ArithmeticError(f"No witness through published upper bound for order {n}")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("orders",type=int,nargs="+")
    for n in p.parse_args().orders:
        result=solve(n)
        print(n,result["minimum"],result["scans"],flush=True)
        (HERE/f"order-{n}.json").write_text(json.dumps(result,indent=2)+"\n")
