"""Enumerate all relevant pairs and check the power sums in Python integers."""
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_longlong
import json
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
lib = CDLL(str(HERE / ("enumerate.dll" if os.name == "nt" else "enumerate.so")))
callback = CFUNCTYPE(None, c_int, POINTER(c_int), POINTER(c_int))
lib.enumerate_constant.argtypes = [c_int, c_int, c_longlong, callback]
lib.enumerate_constant.restype = c_int


def normalize(x, y):
    width = max(x[-1], y[-1])
    reflected = [tuple(width-v for v in reversed(row)) for row in (x, y)]
    return min(tuple(sorted((x, y))), tuple(sorted(reflected)))


def symmetric(x, y):
    if len(x) % 2:
        return len({a+b for a, b in zip(x, reversed(y))}) == 1
    return len({a+b for row in (x, y) for a, b in zip(row, reversed(row))}) == 1


def verify(size, width, divisor):
    found = []
    def receive(n, x, y):
        found.append((tuple(x[:n]), tuple(y[:n])))
    record = callback(receive)
    upper = width**size // 4**(size-1)
    for c in range(divisor, upper+1, divisor):
        if lib.enumerate_constant(size, width, c, record) != 0:
            raise RuntimeError("Input exceeds the library's fixed safe limits")
    pairs = set()
    for x, y in found:
        assert len(x) == len(y) == size and not set(x).intersection(y)
        assert min(x) == 0 and max(x+y) <= width
        assert all(sum(a**k for a in x) == sum(b**k for b in y) for k in range(1, size))
        pairs.add(normalize(x, y))
    rows = [dict(x=x, y=y, diameter=max(x+y), symmetric=symmetric(x, y))
            for x, y in sorted(pairs, key=lambda pair:(max(pair[0]+pair[1]), pair))]
    return dict(size=size, width=width, divisor=divisor, max_constant=upper,
                constants_checked=upper//divisor, pairs=rows)


if __name__ == "__main__":
    results = []
    for task in [(6, 46, 7200), (7, 84, 3326400), (8, 96, 1210809600)]:
        print("Checking", task, flush=True)
        result = verify(*task)
        print(json.dumps(result), flush=True)
        results.append(result)
    (HERE/"classified.json").write_text(json.dumps(results, indent=2)+"\n", encoding="utf-8")
