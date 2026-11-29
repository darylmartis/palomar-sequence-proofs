module

public import Mathlib

@[expose] public section

/-!
# Counting exactly-one-neighbor patterns in four-column arrays

Formal statement adapted from @kaceymon's contribution to Left to Solve (#63691).
R. H. Hardin introduced OEIS A221022 in 2012. Colin Barker proposed the
generating function and closed formula in 2018. See https://oeis.org/A221022.

Mark a cell when exactly one equal-colored neighbor lies horizontally, vertically,
or on the chosen antidiagonal. A binary output is counted once, regardless of
how many colorings realize it. There is no wrapping at the strip boundary.
There are 16 possible binary rows, but some words of such rows are impossible.
The theorem counts the realizable words at every height via a rational generating
function, with an explicit formula from height four. The proof classifies output
prefixes by their possible continuations using a 45-state automaton.
-/

namespace OMA.S_oeis_a221022

open PowerSeries

/-- Neighbor relation between cells of an n X 4 array: same row and adjacent columns, same column
and adjacent rows, or one row down and one column left (or the reverse). -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
  (p.1.val + 1 = q.1.val ∧ q.2.val + 1 = p.2.val) ∨
  (q.1.val + 1 = p.1.val ∧ p.2.val + 1 = q.2.val)

/-- The equals-one map of an array: a cell is marked exactly when one of its neighbors carries the
same value. -/
def eqOneMap {n : ℕ} (A : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) : Prop :=
  {q | IsNbr p q ∧ A q = A p}.ncard = 1

/-- a(n): the number of distinct equals-one maps of n X 4 arrays over 0..3. -/
noncomputable def a (n : ℕ) : ℕ := (Set.range (eqOneMap (n := n))).ncard

/-- The sequence from the entry's offset 1. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 1 ≤ n then (a n : ℚ) else 0

/-- The positive-index generating function and closed formula for height at least four. -/
abbrev PalomarTarget : Prop :=
    A * ((1 - 4 * X) * (1 - 16 * X)) =
      2 * X * (4 + 4 * X + 313 * X ^ 2 + 2108 * X ^ 3 + 832 * X ^ 4) ∧
    ∀ n : ℕ, 3 < n → (a n : ℤ) = 16 ^ n - 81 * 2 ^ (2 * n - 3)

/-- The two identities for the equals-one map counts. -/
theorem main : PalomarTarget := by
  sorry

end OMA.S_oeis_a221022
