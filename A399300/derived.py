"""Check the prime-pattern deductions and exact Goldbach prefixes at positions 11–19."""
import json
from pathlib import Path
from flint import fmpz
from patterns import patterns,prime_list

HERE=Path(__file__).parent
DATA=[
    (11,47,168478035660,"exhaustive"),
    (12,53,1418575498620,"exhaustive"),
    (13,59,186460616596380,"exhaustive"),
    (14,61,79287805466244209+61,"A257168"),
    (15,67,14094050870111867483+67,"A257307"),
    (16,73,47710850533373130107+73,"A257370"),
    (17,79,1620784518619319025971+79,"Waldvogel 1997"),
    (18,83,2845372542509911868266807+83,"Waldvogel and Leikauf 2000"),
    (19,89,630134041802574490482213901+89,"Chermoni and Wroblewski 2011"),
]


def verify():
    rows=[]
    for k,q,n,source in DATA:
        ps=prime_list(q)[1:]
        for smaller in ps[:-1]:
            assert not patterns(k,smaller)
        tuples=patterns(k,q)
        gold=tuple(p for p in ps if 2*p<=n and fmpz(n-p).is_prime())
        assert n%2==0 and len(gold)==k and gold[-1]==q and gold in tuples
        if k in (14,15):
            assert len(tuples)==1
        rows.append(dict(position=k,target=q,even_number=n,interpretation="least" if k<=15 else "upper bound",
                         admissible_prefixes=len(tuples),goldbach_primes=list(gold),source=source))
    (HERE/"goldbach-results.json").write_text(json.dumps(rows,indent=2)+"\n")
    print("Checked all nine target primes and witnesses.")


if __name__=="__main__":
    verify()
