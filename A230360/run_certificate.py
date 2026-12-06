"""Small standalone rational proof of a 13-term zero run at infinitely many starts."""
from bisect import bisect_right
from fractions import Fraction as F
from math import log
from check import words


def log_bounds(x):
    t=(x-1)/(x+1)
    assert 0<=t<1
    m=60
    lo=2*sum(t**(2*k+1)/(2*k+1) for k in range(m))
    return lo,lo+2*t**(2*m+1)/((2*m+1)*(1-t*t))


def verify_interval(low,high):
    us,vs=words(4,11),words(3,14)
    for step in range(13):
        assert F(3,4)<=low<high<=F(9,4)
        for u in us:
            # The first ternary prefix whose upper endpoint divided by the
            # smallest base-four mantissa is above the interval's lower edge.
            cut=(2*low*3**14*u/4**11-1)/2
            k=bisect_right(vs,cut)
            if k<len(vs):
                assert F(3*vs[k]*4**11,3**14*(3*u+1))>=high
        low,high=low*F(4,3),high*F(4,3)
        if low>=F(9,4):
            low,high=low/3,high/3


def find_start(a,b):
    alpha=log(4)/log(3)
    p,q=F(alpha).limit_denominator(10**9).as_integer_ratio()
    inv=pow(p,-1,q)
    target=(log(float(a))+log(float(b)))/(2*log(3))
    center=round(q*target)
    candidates=sorted({(j*inv)%q for j in range(center-50,center+51)})
    l4,h4=log_bounds(F(4))
    l3,h3=log_bounds(F(3))
    _,ha=log_bounds(a)
    lb,_=log_bounds(b)
    for m in candidates:
        k=round(m*alpha-target)
        if m*l4-k*h3>ha and m*h4-k*l3<lb:
            return m+1,k
    raise ValueError("No certified example found")


if __name__=="__main__":
    scale=2**42
    a,b=F(8435417337835,scale),F(8435417407866,scale)
    verify_interval(a,b)
    n,k=find_start(a,b)
    print(f"Every start from this open interval forces 13 zeros. Example begins at n={n}; ternary exponent {k}.")
