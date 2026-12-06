"""Use the four boundary corners to accelerate the same exact-cover test."""
from ctypes import CDLL, POINTER, c_int, c_ulonglong
import os
import sys
import json
import math
from itertools import islice
from pathlib import Path
from tiles import Board, HERE, KNOWN, size_sets

lib=CDLL(str(HERE/("batch.dll" if os.name=="nt" else "batch.so")))
lib.begin_board.argtypes=[c_int]
lib.add_tile.argtypes=[c_int,c_int,c_int,POINTER(c_ulonglong),POINTER(c_int)]
lib.pack_group.argtypes=[POINTER(c_ulonglong),c_int,c_int,POINTER(c_int)]
lib.pack_group.restype=c_ulonglong


def load_board(b):
    lib.begin_board(b.side)
    shapes=[]
    ids={}
    for i,(v,variants) in enumerate(b.shapes.items()):
        ids[v]=i
        for mask,w,h,vs in variants:
            rows=[0]*(4*h)
            while mask:
                bit=mask&-mask
                pos=bit.bit_length()-1
                xy,t=divmod(pos,4)
                y,x=divmod(xy,b.side)
                rows[4*y+t]|=1<<x
                mask-=bit
            row_data=(c_ulonglong*len(rows))(*rows)
            vertices=(c_int*6)(*(value for vertex in vs for value in vertex))
            assert lib.add_tile(i,w,h,row_data,vertices)==len(shapes)
            shapes.append((v,vs))
    return ids,shapes


def solve(n):
    target=KNOWN[n]
    areas=sorted({s*s*q for q in (1,2) for s in range(1,math.isqrt(target)+1) if s*s*q<=target})
    least=sum(sorted({s*s*q for s in range(1,n+1) for q in (1,2)})[:n])
    scans=[]
    for a in areas:
        if 2*a<least:continue
        b=Board(a)
        ids,shapes=load_board(b)
        count=nodes=0
        out=(c_int*(3*n))()
        gen=size_sets(list(b.shapes),n,2*a)
        while sets:=list(islice(gen,64)):
            count+=len(sets)
            masks=[sum(1<<ids[v] for v in sizes) for sizes in sets]
            nodes+=lib.pack_group((c_ulonglong*len(masks))(*masks),len(masks),n,out)
            if out[0]>=0:
                witness=[]
                for i in range(n):
                    k,x,y=out[3*i:3*i+3]
                    v,vs=shapes[k]
                    witness.append([v,[[x+u,y+w] for u,w in vs]])
                return dict(order=n,minimum=a,grid_side=b.side,scans=scans+[[a,count,nodes]],witness=witness)
        scans.append([a,count,nodes])
        print("Excluded",n,a,count,nodes,flush=True)
    raise ArithmeticError(n)


if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        result=solve(n)
        (HERE/f"batch-order-{n}.json").write_text(json.dumps(result,indent=2)+"\n")
        print("Minimum",n,result["minimum"],flush=True)
