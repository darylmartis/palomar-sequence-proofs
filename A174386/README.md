# Fifteen unequal isosceles right triangles tile a square of area 324

Daryl Martis, with AI assistance · 6 December 2026

The conjectured minimum area of a square dissected into 15 unequal isosceles right triangles was 441. The diagram gives a dissection of an 18-by-18 square, whose area is 324. It therefore disproves the proposed list of minima. Each triangle has area equal to a square or half a square, as required. [OEIS conjecture](https://oeis.org/A174386) · [Left to Solve](https://lefttosolve.com/p/oeis-a174386)

![Order-15 square dissection with each tile labeled by twice its area](order15.png)

The numbers in the diagram are twice the tile areas. They are 1, 2, 4, 8, 16, 18, 25, 32, 36, 49, 50, 64, 81, 100 and 162. They sum to 648. The [integer coordinates](strong-order-15.json) specify every vertex. To verify the example independently, run `python check_witnesses.py`. The checker verifies the side lengths, inequalities of sizes, containment, disjoint interiors and total area directly from the coordinates.

## Minimum area by order

| Order | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Area found by exhaustive search | 49 | 98 | 121 | 196 | 128 | 196 | 289 | 242 | **324** | 441 | 484 |

The [geometric argument](method.md) reduces the continuous problem to an integer grid. At order 15 only four smaller areas pass the initial size bound. Areas 242, 256, 288 and 289 admit respectively 1, 1, 5 and 3 possible sets of tile sizes. All ten sets fail the placement test. The order-15 counterexample itself only requires checking the displayed construction. Each order has a separate JSON file with its search counts and a witness.

To reproduce the batch search with Python 3 and GCC on Linux, run the following commands from this directory.

```sh
gcc -std=c99 -O3 -fPIC -shared batch.c -o batch.so
python batch.py 7 8 9 10 11 12 13 14 15 16 17
python check_witnesses.py
```

The smaller reference implementation can also be run as `python tiles.py 15`. It enumerates placements by the first uncovered grid atom. The batch implementation tries groups of at most 64 admissible size sets at once. It can branch on an uncovered corner or on a tile size required by every surviving set. For each grid line it tracks the signed length of as-yet unmatched edges. Each nonzero deficit requires at least two further edges unless one available edge could cancel it alone. The remaining edges must also supply the total absolute deficit. An exposed straight boundary interval closed at both ends must be a sum of whole tile-edge lengths. These necessary conditions remove branches sooner.

Geoffrey H. Morley compiled the original sequence. The historical catalogues include primitive, doubly divisible and non-ultraperfect classes with differing coverage. The order-15 catalogue comparisons establish the context for this independently found arrangement. Priority for the particular dissection remains unconfirmed. [Historical catalogues](https://www.squaring.net/downloads/downloads.html)
