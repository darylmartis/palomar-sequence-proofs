"""Independent verifier of the full interval certificate. Python standard library."""
import gzip
import hashlib
import json
import sys
from functools import cache
from pathlib import Path

HERE=Path(__file__).parent
TWO=[2,3,4,10,36,40,82,256]
THREE=[5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,
       4132,9828,9832,10662,10666,562576,562578]


def contains_max(x,b):
    while x:
        x,d=divmod(x,b)
        if d==b-1:
            return True
    return False


@cache
def place(b,e):
    return b**e


def end(x,b,e):
    assert 3<=b<=x and e>=0
    pos=place(b,e)
    q=x//pos
    assert q%b==b-1
    return (q+1)*pos


def verify(exponent):
    x=2
    bounds={2:[],3:[]}
    sha=hashlib.sha256()
    with gzip.open(HERE/f"cover-{exponent}.txt.gz","rb") as stream:
        for rows,line in enumerate(stream,1):
            sha.update(line)
            assert x<=10**exponent
            if line==b"0\n":
                # Exhaust *all* bases on these singleton rows, independently of the search.
                count=sum(contains_max(x,b) for b in range(2,x+2))
                assert count in bounds
                bounds[count].append(x)
                x+=1
            else:
                b,e,c,f=map(int,line.split())
                assert b!=c
                y=min(end(x,b,e),end(x,c,f))
                assert y>x
                x=y
    assert x>10**exponent and bounds=={2:TWO,3:THREE}
    out=dict(power10=exponent,rows=rows,sha256_uncompressed=sha.hexdigest(),
             exactly_two=bounds[2],exactly_three=bounds[3])
    (HERE/f"verified-{exponent}.json").write_text(json.dumps(out,indent=2)+"\n")
    print(f"All values 2 through 10^{exponent} covered by {rows} rows; exactly {len(TWO)} two-base and {len(THREE)} three-base exceptions.")


if __name__=="__main__":
    verify(int(sys.argv[1]))
