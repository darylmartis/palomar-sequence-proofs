"""Compare with direct enumeration of every multiset on small domains."""
from itertools import combinations, combinations_with_replacement
import json

from run import HERE, normalize, verify


def direct(size, width):
    fingerprints = {}
    for row in combinations_with_replacement(range(width+1), size):
        moments = tuple(sum(x**k for x in row) for k in range(1, size))
        fingerprints.setdefault(moments, []).append(row)
    return {normalize(x, y) for rows in fingerprints.values() for x, y in combinations(rows, 2)
            if min(x+y) == 0}


if __name__ == "__main__":
    for size, width in [(2, 7), (3, 9), (4, 9), (5, 10)]:
        got = verify(size, width, 1)["pairs"]
        assert {(row["x"], row["y"]) for row in got} == direct(size, width)
    tables = json.loads((HERE/"classified.json").read_text())
    other = json.loads((HERE/"result.json").read_text())
    assert other["solutions"] == [[r["x"], r["y"]] for r in tables[1]["pairs"]]
    for row, expected in zip(tables, [46, 84, 96]):
        nonsymmetric = [pair for pair in row["pairs"] if not pair["symmetric"]]
        assert len(nonsymmetric) == 1 and nonsymmetric[0]["diameter"] == expected
    print("All four direct comparisons and all three classifications passed.")
