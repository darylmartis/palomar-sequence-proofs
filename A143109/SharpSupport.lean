import Mathlib

namespace SharpSupport
open scoped BigOperators

def mono (a b : ℕ) (x y : ℂ) : ℂ := x^a*y^b

theorem diagonal_test (s t w : ℂ) (hs : s ≠ 1) (ht : t ≠ 1) (hst : s ≠ t)
    (F : ℂ → ℂ → ℂ) (a b : ℕ)
    (hinv : ∀ x y, F (s*x) (t*y) = w*F x y)
    (hline : ∀ x y, x+y=1 → F x y=mono a b x y) : s^a*t^b=w := by
  let x : ℂ := (1-t)/(s-t)
  let y : ℂ := (s-1)/(s-t)
  have hden : s-t ≠ 0 := sub_ne_zero.mpr hst
  have hx : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hden
  have hy : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs) hden
  have h₁ : x+y=1 := by dsimp [x,y]; field_simp; ring
  have h₂ : s*x+t*y=1 := by dsimp [x,y]; field_simp; ring
  have h := hinv x y
  rw [hline _ _ h₂,hline _ _ h₁] at h
  simp only [mono,mul_pow] at h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero a hx) (pow_ne_zero b hy))
  calc
    s^a*t^b*(x^a*y^b) = (s^a*x^a)*(t^b*y^b) := by ring
    _ = w*(x^a*y^b) := h

theorem weight (d : ℕ) (hd : 3 ≤ d) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (hS : ∀ v ∈ S, d ∣ v.1+2*v.2) (a b : ℕ)
    (hline : ∀ x y : ℂ, x+y=1 → (∑ v ∈ S, c v * mono v.1 v.2 x y) = mono a b x y) :
    d ∣ a+2*b := by
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ (by omega)
  have hn : z ≠ 0 := hz.ne_zero (by omega)
  have h₁ : z ≠ 1 := by
    intro H
    have := (hz.pow_eq_one_iff_dvd 1).mp (by simpa using H)
    exact (by omega : ¬ d ≤ 1) (Nat.le_of_dvd (by decide) this)
  have h₂ : z^2 ≠ 1 := by
    intro H
    have := (hz.pow_eq_one_iff_dvd 2).mp H
    exact (by omega : ¬ d ≤ 2) (Nat.le_of_dvd (by decide) this)
  have h₃ : z ≠ z^2 := by
    intro H
    apply h₁
    apply mul_left_cancel₀ hn
    rw [mul_one,← pow_two,← H]
  have inv : ∀ x y : ℂ, (∑ v ∈ S, c v * mono v.1 v.2 (z*x) (z^2*y)) =
      1*(∑ v ∈ S, c v * mono v.1 v.2 x y) := by
    intro x y
    rw [one_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hw := (hz.pow_eq_one_iff_dvd _).mpr (hS v hv)
    simp only [mono,mul_pow]
    rw [pow_add,pow_mul] at hw
    calc
      _ = c v * ((z^v.1*(z^2)^v.2)*(x^v.1*y^v.2)) := by ring
      _ = _ := by rw [hw,one_mul]
  have hh := diagonal_test z (z^2) 1 h₁ h₂ h₃
    (fun x y => ∑ v ∈ S, c v * mono v.1 v.2 x y) a b inv hline
  apply (hz.pow_eq_one_iff_dvd _).mp
  rwa [pow_add,pow_mul]

theorem degree_classification (d a b : ℕ) (hd : 3 ≤ d) (hs : a+b ≤ d)
    (hw : d ∣ a+2*b) : (a=0 ∧ b=0) ∨ a+2*b=d ∨ (a=0 ∧ b=d) := by
  obtain ⟨k,hk⟩ := hw
  have h : d*k ≤ d*2 := by omega
  have hh : k ≤ 2 := (Nat.le_of_mul_le_mul_left h (by omega))
  interval_cases k <;> omega

#print axioms weight
#print axioms degree_classification
end SharpSupport
