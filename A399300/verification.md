# Nine kernel-checked Goldbach witnesses

Daryl Martis, with AI assistance · 6 December 2026

For each of the nine even numbers in the [results table](README.md), Lean proves that the displayed target is the prime in the claimed position when the smaller summands in Goldbach partitions are sorted in increasing order. For example, 89 is the nineteenth such prime for 630,134,041,802,574,490,482,213,990.

[GoldbachKernel.lean](GoldbachKernel.lean) defines the set of smaller prime summands through the target. It proves a Lucas primality certificate checker sound and checks each excluded prime summand using a proper divisor of its partner. [GoldbachWitnesses.lean](GoldbachWitnesses.lean) contains the certificates and nine theorems, named `Goldbach399300.term11_attained` through `Goldbach399300.term19_attained`. The certificate chain starts at 2 and verifies 885 more prime entries.

The formal results establish attainment at all nine displayed numbers. For positions 11–15 the separate minimality arguments and their dependencies are in the [mathematical write-up](README.md). For positions 16–19 the witnesses give upper bounds. Whether each is the first possible witness is open.

Both files compiled with Lean 4.33.1 and the mathlib dependency of the Left to Solve environment. To repeat the check in that environment, put both files in the same directory and run the following commands from that directory using a POSIX shell.

```sh
lake env sh -c 'export LEAN_PATH=".:$LEAN_PATH"; lean -o GoldbachKernel.olean GoldbachKernel.lean && lean -o GoldbachWitnesses.olean GoldbachWitnesses.lean'
```

In a file importing `GoldbachWitnesses`, `#print axioms` on every theorem reported only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
