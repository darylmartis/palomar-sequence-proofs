# Exact minimum square areas at orders 18, 19 and 20

Daryl Martis, with AI assistance · 6 December 2026

| Number of triangles | Proposed minimum | Verified minimum | Certificate |
| --- | --- | --- | --- |
| 18 | 722 | **512** | [Coordinates and exclusions](batch-order-18.json) |
| 19 | 722 | **578** | [Coordinates and exclusions](batch-order-19.json) |
| 20 | 1024 | **529** | [Coordinates and area bound](batch-order-20.json) |

The order-19 upper bound of 578 is due to PerthMoose. Their earlier submission left its optimality open. The search excludes every smaller area. At order 19 only areas 484, 512, 529 and 576 pass the initial bound, admitting 0, 1, 7 and 33 sets of sizes. At order 18 the corresponding areas are 400, 441, 450 and 484, admitting 0, 2, 0 and 13 sets. None of those sets tile the square in question. The area-512 and area-578 constructions use integer working coordinates scaled by $1/\sqrt2$ to give their physical lengths. [PerthMoose's earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/188894) · [OEIS A174386](https://oeis.org/A174386)

## A direct optimality proof at order 20

![Twenty unequal triangles filling a 23-by-23 square, labeled by doubled area](order20.png)

The 20 smallest allowable distinct doubled triangle areas are

$$1,2,4,8,9,16,18,25,32,36,49,50,64,72,81,98,100,121,128,144.$$

They sum to 1058. Any 20 distinct admissible triangles therefore have total area at least 529. The figure fills a 23-by-23 square using exactly these sizes, so the lower bound is attained. The coordinates permit verification using integer arithmetic alone.

Run `python check_witnesses.py` to check the three geometric constructions directly. Run `python batch.py 18 19 20` after compiling the search as described in the [earlier report](README.md). The [geometric reduction](method.md) gives the completeness argument for the finite search.
