import Std

/-! Finite stopping times for the variable-multiplier recurrence in OEIS A087676/A087677. -/
namespace Martis.ApproximateMultiplication

/-- Three times the rational orbit value at time j. -/
def numerator (n : Nat) : Nat → Nat
  | 0 => n
  | j + 1 => n * (numerator n j / 3)

/-- Changing digit s+j of the parameter first affects digit s of the j-th numerator. -/
theorem perturb (j s n t : Nat) :
    ∃ u, numerator (n + 3^(s+j)*t) j =
      numerator n j + 3^s * (n^j*t + 3*u) := by
  induction j generalizing s with
  | zero => exact ⟨0, by simp [numerator]⟩
  | succ j ih =>
    obtain ⟨u, h⟩ := ih (s+1)
    rw [show s+1+j = s+(j+1) by omega] at h
    let m := n + 3^(s+(j+1))*t
    change numerator m j = _ at h
    have hd : numerator m j / 3 =
        numerator n j / 3 + 3^s * (n^j*t + 3*u) := by
      rw [h, Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
    refine ⟨n*u + 3^j*t*(numerator m j / 3), ?_⟩
    change (n + 3^(s+(j+1))*t) * (numerator m j / 3) = _
    rw [Nat.add_mul, hd, Nat.mul_add, numerator, ← hd]
    rw [Nat.pow_add, Nat.pow_succ 3 j, Nat.pow_succ n j]
    grind

/-- All values at times 0,...,k-1 have a nonzero numerator modulo 3. -/
def survives (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => survives n k && (numerator n k % 3 != 0)

theorem stable (k n t : Nat) : survives (n + 3^k*t) k = survives n k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [survives]
    have hk := ih (3*t)
    rw [← Nat.mul_assoc, ← Nat.pow_succ] at hk
    rw [hk]
    obtain ⟨u, h⟩ := perturb k 1 n t
    rw [Nat.add_comm 1 k] at h
    simp only [Nat.pow_one] at h
    rw [h, Nat.add_mul_mod_self_left]

theorem unitPower (n k : Nat) (hn : n % 3 ≠ 0) : n^k % 3 ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h₁ : n^k % 3 = 1 ∨ n^k % 3 = 2 := by omega
    have h₂ : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h₁ with h | h <;> rcases h₂ with g | g <;> rw [h,g] <;> decide

theorem initialUnit (n k : Nat) (h : survives n (k+1) = true) : n % 3 ≠ 0 := by
  induction k with
  | zero => simpa [survives, numerator] using h
  | succ k ih =>
    exact ih (Bool.and_eq_true_iff.mp h).1

theorem digit (k n t : Nat) :
    numerator (n+3^k*t) k % 3 = (numerator n k % 3 + (n^k % 3)*t) % 3 := by
  obtain ⟨u,h⟩ := perturb k 0 n t
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
  rw [h, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.add_mod]
  symm; rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mod]

def mark (k n : Nat) : Nat := (survives n k).toNat

/-- Each surviving residue has two surviving children and one newly stopping child. -/
theorem children (k n : Nat) :
    mark (k+1) (n+3^k*0) + mark (k+1) (n+3^k*1) + mark (k+1) (n+3^k*2) =
      2 * mark k n := by
  simp only [mark, survives, stable, digit]
  cases h : survives n k with
  | false => simp
  | true =>
    have hu : n^k % 3 ≠ 0 := by
      cases k with
      | zero => simp
      | succ k => exact unitPower _ _ (initialUnit _ _ h)
    have ha : numerator n k % 3 = 0 ∨ numerator n k % 3 = 1 ∨ numerator n k % 3 = 2 := by omega
    have hb : n^k % 3 = 1 ∨ n^k % 3 = 2 := by omega
    rcases ha with a | a | a <;> rcases hb with b | b <;> rw [a,b] <;> decide

/-- Sum over the integers from zero to m-1. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumBelow f m + f m

theorem sumBelowAdd (f : Nat → Nat) (m l : Nat) :
    sumBelow f (m+l) = sumBelow f m + sumBelow (fun x => f (m+x)) l := by
  induction l with
  | zero => simp [sumBelow]
  | succ l ih =>
    change sumBelow f (m+l) + f (m+l) = sumBelow f m + (sumBelow (fun x => f (m+x)) l + f (m+l))
    rw [ih, Nat.add_assoc]

theorem sumBelowZip (f g h : Nat → Nat) (m : Nat) :
    sumBelow f m + sumBelow g m + sumBelow h m = sumBelow (fun x => f x + g x + h x) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumBelow] at *; omega

theorem sumBelowThree (f : Nat → Nat) (m : Nat) :
    sumBelow f (m*3) = sumBelow (fun x => f x + f (m+x) + f (m*2+x)) m := by
  rw [show m*3 = m*2 + m by omega, sumBelowAdd, show m*2 = m+m by omega, sumBelowAdd]
  exact sumBelowZip _ _ _ _

theorem sumBelowTwice (f : Nat → Nat) (m : Nat) :
    sumBelow (fun x => 2 * f x) m = 2 * sumBelow f m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumBelow, ih]; omega

/-- Of the 3^k possible starting residues, exactly 2^k miss all of the first k integer tests. -/
theorem count (k : Nat) : sumBelow (mark k) (3^k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ 3, sumBelowThree]
    have pointwise (x : Nat) :
        mark (k+1) x + mark (k+1) (3^k+x) + mark (k+1) (3^k*2+x) = 2 * mark k x := by
      simpa [Nat.add_comm] using children k x
    simp only [pointwise, sumBelowTwice, ih, Nat.pow_succ]
    omega

#print axioms count
end Martis.ApproximateMultiplication
