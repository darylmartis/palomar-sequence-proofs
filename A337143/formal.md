# Lean verifies the full exclusion interval

The theorem `MaxDigitCover.certificate` proves that for **every integer from 562,579 through $10^{1000}$ inclusive**, there exist two distinct bases between 3 and the integer itself in which an actual digit equals the base minus one. Together with bases 2 and $k+1$, this rules out every such integer in both A337143 and A337536.

[MaxDigitKernel.lean](MaxDigitKernel.lean) proves the interval rule using mathlib's `Nat.digits`, then proves that successive checked intervals can be joined. The eleven data modules encode the 216,816 certificate rows starting at 562,579. The checker treats a failed row as a step of length zero, so the proved final endpoint must come from successful coverage. In 212 separate equalities, the Lean kernel recomputes the endpoints from the supplied bases and digit positions.

[MaxDigitCertificate.lean](MaxDigitCertificate.lean) joins the checked pieces. The axiom audit for the final theorem returned only `propext`, `Classical.choice` and `Quot.sound`. The ordinary [independent verifier](verify.py) also counts the exact small exceptions and checks all rows starting at 2. The formal theorem covers the entire interval after the last listed exception.

To recheck in a Lean 4.33.1 mathlib project, put the Lean files in the same directory and run from that directory using a POSIX shell.

```sh
lake env sh -c '
  set -e
  export LEAN_PATH=".:$LEAN_PATH"
  lean -o MaxDigitKernel.olean MaxDigitKernel.lean
  for f in MaxDigitData*.lean; do lean -o "${f%.lean}.olean" "$f"; done
  lean MaxDigitCertificate.lean
'
```
