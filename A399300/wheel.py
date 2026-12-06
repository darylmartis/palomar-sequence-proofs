"""List all residue classes still capable of attaining a target prime."""
from math import isqrt


def primes(n):
    return [k for k in range(2,n+1) if all(k%d for d in range(2,isqrt(k)+1))]


def wheel(k,target,cut=19):
    ps=primes(target)[1:]
    last=1<<(len(ps)-1)
    rows=[(0,(last<<1)-1)]
    modulus=2
    for p in primes(cut)[1:]:
        allowed=[sum(1<<j for j,q in enumerate(ps) if q%p!=a) for a in range(p)]
        nxt=[]
        for r,mask in rows:
            for z in range(r,r+modulus*p,modulus):
                bits=mask&allowed[z%p]
                if bits&last and bits.bit_count()>=k:
                    nxt.append((z,bits))
        modulus*=p
        rows=nxt
    return ps,modulus,sorted(rows)


if __name__=="__main__":
    for k,q in enumerate([43,47,53,59,61,67,73,79],10):
        ps,m,r=wheel(k,q)
        print(k,q,m,len(r),flush=True)
