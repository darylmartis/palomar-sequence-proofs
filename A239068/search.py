"""Enumerate normalized size-seven ideal Prouhet--Tarry--Escott pairs of diameter at most 84."""
from functools import cache
from math import prod
import json
from pathlib import Path


def canonical(x, y):
    width=max(x[-1],y[-1])
    a=tuple(sorted((tuple(x),tuple(y))))
    b=tuple(sorted((tuple(width-u for u in reversed(x)),tuple(width-v for v in reversed(y)))))
    return min(a,b)


def enumerate_pairs(degree, width, divisor):
    size = degree+1
    max_constant = width**size // 4**(size-1)
    sols=set()
    tests=0
    for constant in range(divisor,max_constant+1,divisor):
        divs=[v for v in range(1,width+1) if constant%v==0]
        allowed={v:sum(1<<t for t in range(width+1)
                        if t!=v and constant%abs(t-v)==0) for v in divs}
        @cache
        def factors(residue, start, left):
            if left==1:
                return [residue] if start<=residue<=width else []
            return [v for v in divs if v>=start and v**left<=residue<=v*width**(left-1)
                    and residue%v==0]
        def extend(prefix, residue, start, left, mask):
            nonlocal tests
            for v in factors(residue,start,left):
                active=mask & allowed[v]
                # Every root of Q(x)-Q(0) has multiplicity at most two.
                if 2*active.bit_count()<size: continue
                y=prefix+(v,)
                if left>1:
                    extend(y,residue//v,v,left-1,active)
                    continue
                tests+=1
                roots=[]
                q0=(-1)**size * constant
                while active:
                    bit=active & -active
                    x=bit.bit_length()-1
                    active-=bit
                    if prod(x-u for u in y)!=q0:continue
                    roots.append(x)
                    if sum(q0//(x-u) for u in y)==0:roots.append(x)
                if len(roots)==size:
                    assert all(sum(x**j for x in roots)==sum(z**j for z in y) for j in range(1,size))
                    sols.add(canonical(roots,y))
        extend((),constant,1,size,(1<<(width+1))-1)
        factors.cache_clear()
    return {'degree':degree,'width_bound':width,'universal_divisor':divisor,
            'constants_tested':max_constant//divisor,'factorizations_after_filters':tests,
            'solutions':sorted(sols)}


if __name__=='__main__':
    result=enumerate_pairs(6,84,3326400)
    print(json.dumps(result),flush=True)
    Path(__file__).with_name('result.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
