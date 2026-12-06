"""Independent exact gap and rational density verifier; Python standard library."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import json
import sys

HERE=Path(__file__).parent
PREC=10**16


def words(b,l):
    # Generate all length-l suffixes by interpreting ordinary binary words in base b.
    return sorted(b**l+int(format(i,"b"),b) for i in range(2**l))


def log_lower(a,b):
    z=PREC*(b-a)//(a+b)
    v=z
    s=0
    for k in range(10):
        s+=2*v//(2*k+1)
        v=v*z*z//(PREC*PREC)
    return s


def verify(data):
    i,j,s=data["depth4"],data["depth3"],data["scale"]
    holes=data["gaps"]
    assert holes[-1]==[3*s//2,9*s//4] and s%4==0
    assert all(3*s//4<=a<b<=9*s//4 for a,b in holes)
    assert all(b<=c for (_,b),(c,_) in zip(holes,holes[1:]))
    us,vs=words(4,i),words(3,j)
    norm=s*4**i
    ends=[b for a,b in holes[:-1]]
    for u in us:
        left_factor=2*3**j*u
        right_factor=3**j*(3*u+1)
        k=h=0
        while k<len(vs) and h<len(ends):
            a,b=holes[h]
            v=vs[k]
            if 3*v*norm>=b*right_factor:
                # Skip all gaps left of this closed ratio interval.
                h=bisect_right(ends,3*v*norm//right_factor,lo=h+1)
            else:
                # Only way this open gap and closed interval can be disjoint.
                assert (2*v+1)*norm<=a*left_factor
                threshold=((a*left_factor//norm)-1)//2
                k=bisect_right(vs,threshold,lo=k+1)
    t=Fraction(1,2)
    log3_upper=2*sum(t**(2*k+1)/(2*k+1) for k in range(40))+2*t**81/(81*(1-t*t))
    mass=Fraction(sum(log_lower(a,b) for a,b in holes),PREC)
    bound=mass/log3_upper
    print(f"Checked {len(holes)} disjoint gaps. Lower density exceeds {int(bound*10**9)}/1000000000.")
    return int(bound*10**9)


if __name__=="__main__":
    verify(json.loads((HERE/sys.argv[1]).read_text()))
