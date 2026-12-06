"""Find and independently validate occasional positive terms at large indices."""
from pathlib import Path
import sys
import json

HERE=Path(__file__).parent


def locate(m, limit):
    p=4**m
    q=1
    while 3*q <= 4*p//3:
        q*=3
    if p>(3*q-1)//2:
        return None
    def overlap(a,b,p,q):
        return min(a+(p-1)//3,b+(q-1)//2)-max(a,b)
    stack=[(p,q,p,q)]
    visits=0
    while stack and visits<limit:
        a,b,p,q=stack.pop()
        visits+=1
        if p==q==1:
            assert a==b
            return a,visits
        if (p-1)*2 >= (q-1)*3:
            p//=4
            kids=[(a,b,p,q),(a+p,b,p,q)]
        else:
            q//=3
            kids=[(a,b,p,q),(a,b+q,p,q)]
        ranked=sorted((overlap(*child),child) for child in kids)
        stack.extend(child for quality,child in ranked if quality>=0)
    return None


def expansion(x,b):
    out=[]
    while x:
        x,d=divmod(x,b)
        out.append(str(d))
    return ''.join(reversed(out))


if __name__=="__main__":
    sys.set_int_max_str_digits(0)
    start,tries,limit=map(int,sys.argv[1:])
    for n in range(start,start+tries):
        found=locate(n-1,limit)
        if found is None:
            continue
        x,visits=found
        s,t=expansion(x,4),expansion(x,3)
        assert set(s)==set(t)=={'0','1'} and len(s)==n and int(t,3)==int(s,4)==x
        (HERE/f"witness-{start}.json").write_text(json.dumps(dict(base4_length=n,base3_length=len(t),base4=s,base3=t,decimal=str(x)))+"\n")
        print(n,len(t),len(str(x)),visits,flush=True)
        break
