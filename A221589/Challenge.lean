module

public import Mathlib

@[expose] public section

/- Adapted from the Left to Solve statement in PR #65701 and proof in PR #79419. -/

/-!
# Counting four-column patterns with king-move neighbors

R. H. Hardin introduced this count in OEIS A221589. In n rows and four columns,
color each square with one of four colors and mark cells that have exactly one
neighbor of the same color. Neighbors may share either a side or a corner.
The theorem proves Colin Barker's generating function (starting at height one)
and his closed formula for every height greater than four. Only distinct markings
are counted. The Lean statement adapts kaceymon's formalization in PR #65701.
-/

namespace OMA.S_oeis_a221589

open PowerSeries

/-- Neighbor relation between cells of an n X 4 array: the cells a chess king can reach in one move. -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
  ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧
    (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))

/-- The equals-one map of an array: a cell is marked exactly when one of its neighbors carries the
same value. -/
def eqOneMap {n : ℕ} (A : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) : Prop :=
  {q | IsNbr p q ∧ A q = A p}.ncard = 1

/-- a(n): the number of distinct equals-one maps of n X 4 arrays over 0..3. -/
noncomputable def a (n : ℕ) : ℕ := (Set.range (eqOneMap (n := n))).ncard

/-- The sequence from the entry's offset 1. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => if 1 ≤ n then (a n : ℚ) else 0

/-- Barker's conjectured g.f. and closed form. -/
abbrev PalomarTarget : Prop :=
    A * ((1 - 4 * X) * (1 - 16 * X)) =
      2 * X * (4 + 10 * X + 336 * X ^ 2 + 322 * X ^ 3 - 1033 * X ^ 4 - 368 * X ^ 5) ∧
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9)

theorem main : PalomarTarget := by
  sorry

end OMA.S_oeis_a221589
