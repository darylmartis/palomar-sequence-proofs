"""Enumerate the distinct local residue patterns for an exact prefix."""
from math import isqrt


def prime_list(bound):
    marks=bytearray([1])*(bound+1)
    marks[:2]=bytes(2)
    for p in range(2,isqrt(bound)+1):
        if marks[p]:
            marks[p*p::p]=bytes((bound-p*p)//p+1)
    return [i for i,v in enumerate(marks) if v]


def patterns(k,target):
    pool=tuple(prime_list(target)[1:])
    masks={pool}
    for p in prime_list(k)[1:]:
        masks={tuple(q for q in row if q%p!=a) for row in masks for a in range(p) if a!=target%p}
        masks={row for row in masks if len(row)>=k}
    assert all(len(row)==k and row[-1]==target for row in masks)
    return sorted(masks)


if __name__=="__main__":
    targets=[47,53,59,61,67,73,79,83,89,97,101,107,109,113,127,131,139,149,151,157]
    for k,t in enumerate(targets,11):
        rows=patterns(k,t)
        print(k,t,len(rows),[tuple(t-x for x in row[::-1]) for row in rows[:3]],flush=True)
