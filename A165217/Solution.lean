module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regions cut out by diagonals parallel to the sides of a regular polygon

Source: https://oeis.org/A165217
Conjecture by Thomas Young, December 23, 2018.
Credit: @darylmartis
-/

namespace OMA.S_oeis_a165217

open Finset

abbrev K (m : ℕ) := CyclotomicField (2 * m) ℚ

/-- Identify the primitive root with exp(πi/m) in a complex embedding. Its
powers then give the vertices in cyclic order. Choosing another primitive root
preserves all polynomial equalities used in the incidence test below. -/
noncomputable def root (m : ℕ) : K m :=
  if h : m = 0 then 0 else
    letI : NeZero m := ⟨h⟩
    letI : NeZero ((2 * m : ℕ) : ℚ) :=
      ⟨Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) h)⟩
    letI : IsCyclotomicExtension {2 * m} ℚ (K m) :=
      CyclotomicField.isCyclotomicExtension (2 * m) ℚ
    IsCyclotomicExtension.zeta (2 * m) ℚ (K m)

/-- The chord with unit-circle endpoints a,b has equation
z + ab conj(z) = a + b. Eliminating z and conj(z) from the three chord
equations gives this determinant. -/
def det {F : Type*} [Field F] (a b c d e f : F) : F :=
  (a * b - c * d) * (a + b - e - f) - (a * b - e * f) * (a + b - c - d)

/-- A third chord passes through the finite crossing of the first two.
Distinct chords at an interior point have distinct endpoints. -/
def extra {F : Type*} [Field F] (a b c d e f : F) : Prop :=
  a ≠ c ∧ a ≠ e ∧ c ≠ e ∧ b ≠ d ∧ b ≠ f ∧ d ≠ f ∧
    a * b ≠ c * d ∧ det a b c d e f = 0

/-- The chord from vertex i to vertex j is parallel to a side exactly when
i+j is odd: its direction is π/2 + π(i+j)/(2m) modulo π. Thus every chord
in this arrangement has one even and one odd endpoint. At the crossing of
(0,2k+1) and (2u,2v+1), count those two chords and every additional chord
through their intersection. -/
noncomputable def mult (m k u v : ℕ) : ℕ := by
  classical
  exact 2 + ((range m ×ˢ range m).filter fun p =>
    extra 1 (root m ^ (2 * k + 1)) (root m ^ (2 * u)) (root m ^ (2 * v + 1))
      (root m ^ (2 * p.1)) (root m ^ (2 * p.2 + 1))).card

/-- Euler's region count for the polygon dissection. The sides enclose one
region and the m(m−2) proper diagonals each add one. An interior crossing of
r diagonals adds a further r−1. The ordered pairs through this crossing number
r(r−1), so giving each pair weight 1/r counts it with exactly that contribution.

Rotate the even endpoint of the first chord to zero (m choices). Its odd endpoint
is 2k+1. A second chord crosses it iff its endpoints alternate with the first:
one lies strictly between 0 and 2k+1 and the other strictly beyond 2k+1. The
two summands distinguish which of those endpoints is even. Boundary edges
have no crossing pairs in this sum. -/
noncomputable def a (m : ℕ) : ℚ :=
  1 + (m : ℚ) * ((m : ℚ) - 2) + m * ∑ k ∈ range m, ∑ i ∈ range k,
    ∑ j ∈ range (m - 1 - k),
      (1 / (mult m k (i + 1) (k + 1 + j) : ℚ) +
       1 / (mult m k (k + 1 + j) i : ℚ))

end OMA.S_oeis_a165217

namespace A165217Proof

theorem exists_sign_automorphism (n : ℕ) [NeZero (4 * n)] (K : Type*)
    [Field K] [CharZero K] [IsCyclotomicExtension {4 * n} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (4 * n)) :
    ∃ σ : K →+* K, σ z = -z := by
  have hhalf : IsPrimitiveRoot (z ^ (2 * n)) 2 :=
    IsPrimitiveRoot.pow (NeZero.pos _) hz (by omega)
  have hpower : z ^ (2 * n + 1) = -z := by
    rw [pow_succ, hhalf.eq_neg_one_of_two_right]
    simp
  have hcop : (2 * n + 1).Coprime (4 * n) := by
    rw [show 4 * n = 2 * (2 * n) by omega, Nat.coprime_mul_iff_right]
    exact ⟨(show Odd (2 * n + 1) from ⟨n, rfl⟩).coprime_two_right,
      by rw [Nat.coprime_self_add_left]; simp⟩
  have hneg : IsPrimitiveRoot (-z) (4 * n) := hpower ▸ hz.pow_of_coprime _ hcop
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (4 * n))
  let s := IsCyclotomicExtension.fromZetaAut hz hirr
  let t := IsCyclotomicExtension.fromZetaAut hneg hirr
  refine ⟨(s.symm.trans t).toRingEquiv.toRingHom, ?_⟩
  change t (s.symm z) = -z
  have hs : s (IsCyclotomicExtension.zeta (4 * n) ℚ K) = z :=
    IsCyclotomicExtension.fromZetaAut_spec hz hirr
  rw [s.symm_apply_eq.mpr hs.symm]
  exact IsCyclotomicExtension.fromZetaAut_spec hneg hirr

theorem sign_pow_even {K : Type*} [Field K] {σ : K →+* K} {z : K}
    (hs : σ z = -z) {i : ℕ} (hi : Even i) : σ (z ^ i) = z ^ i := by
  rw [map_pow, hs, hi.neg_pow]

theorem sign_pow_odd {K : Type*} [Field K] {σ : K →+* K} {z : K}
    (hs : σ z = -z) {i : ℕ} (hi : Odd i) : σ (z ^ i) = -(z ^ i) := by
  rw [map_pow, hs, hi.neg_pow]

end A165217Proof

namespace A165217Proof

/-- If both concurrence determinants vanish, the third chord is one of the
first two. The primed determinant negates the second endpoint of each chord. -/
theorem eq_pair_of_concurrence {K : Type*} [Field K] [CharZero K]
    {a b c d e f : K}
    (hac : a ≠ c) (hbd : b ≠ d) (habcd : a * b ≠ c * d)
    (h : (a*b-c*d)*(a+b-e-f) - (a*b-e*f)*(a+b-c-d) = 0)
    (h' : (a*(-b)-c*(-d))*(a+(-b)-e-(-f)) -
      (a*(-b)-e*(-f))*(a+(-b)-c-(-d)) = 0) :
    (e = a ∧ f = b) ∨ (e = c ∧ f = d) := by
  have den : a*b-c*d ≠ 0 := sub_ne_zero.mpr habcd
  let k := (a*b-e*f)/(a*b-c*d)
  have hk : k * (a*b-c*d) = a*b-e*f := by
    dsimp [k]
    field_simp
  have hx : e = a + k*(c-a) := by
    apply (mul_right_cancel₀ den)
    linear_combination (c-a) * (-hk) - h / 2 + h' / 2
  have hy : f = b + k*(d-b) := by
    apply (mul_right_cancel₀ den)
    linear_combination (d-b) * (-hk) - h / 2 - h' / 2
  have product : k * (k-1) * (c-a) * (d-b) = 0 := by
    rw [hx, hy] at hk
    linear_combination hk
  rcases mul_eq_zero.mp product with hleft | hdb
  · rcases mul_eq_zero.mp hleft with hleft | hca
    · rcases mul_eq_zero.mp hleft with hzero | hone
      · exact Or.inl ⟨by simpa [hzero] using hx, by simpa [hzero] using hy⟩
      · have hkone : k = 1 := sub_eq_zero.mp hone
        exact Or.inr ⟨by simpa [hkone] using hx, by simpa [hkone] using hy⟩
    · exact False.elim (hac (sub_eq_zero.mp hca).symm)
  · exact False.elim (hbd (sub_eq_zero.mp hdb).symm)

theorem no_concurrence {K : Type*} [Field K] [CharZero K]
    {a b c d e f : K}
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hbd : b ≠ d) (habcd : a * b ≠ c * d)
    (h : (a*b-c*d)*(a+b-e-f) - (a*b-e*f)*(a+b-c-d) = 0)
    (h' : (a*(-b)-c*(-d))*(a+(-b)-e-(-f)) -
      (a*(-b)-e*(-f))*(a+(-b)-c-(-d)) = 0) : False := by
  rcases eq_pair_of_concurrence hac hbd habcd h h' with h | h
  · exact hae h.1.symm
  · exact hce h.1.symm

end A165217Proof

namespace A165217Proof

theorem sum_crossings_aux (x : ℚ) (s : ℕ) :
    ∑ k ∈ Finset.range s, (k : ℚ) * (x - 1 - k) =
      s * (s - 1 : ℚ) * (3 * x - 2 * s - 2) / 6 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_crossings (m : ℕ) :
    (∑ k ∈ Finset.range m, ∑ _i ∈ Finset.range k, ∑ _j ∈ Finset.range (m - 1 - k), (1 : ℚ)) =
      (m : ℚ) * (m - 1 : ℚ) * (m - 2 : ℚ) / 6 := by
  calc
    _ = ∑ k ∈ Finset.range m, (k : ℚ) * ((m : ℚ) - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkm := Finset.mem_range.mp hk
      simp [Nat.cast_sub (show k ≤ m - 1 by omega), Nat.cast_sub (show 1 ≤ m by omega)]
      ring
    _ = _ := by rw [sum_crossings_aux]; ring

end A165217Proof

namespace A165217Proof

open OMA.S_oeis_a165217

theorem extra_impossible {F : Type*} [Field F] [CharZero F] {z : F}
    {σ : F →+* F} (hs : σ z = -z) (k u v i j : ℕ) :
    ¬ extra 1 (z ^ (2*k+1)) (z ^ (2*u)) (z ^ (2*v+1))
      (z ^ (2*i)) (z ^ (2*j+1)) := by
  rintro ⟨hac, hae, hce, hbd, _, _, ht, h⟩
  apply no_concurrence hac hae hce hbd ht h
  have hσ := congrArg σ h
  simpa only [det, map_sub, map_add, map_mul, map_one, map_zero,
    sign_pow_even hs (even_two_mul _), sign_pow_odd hs (odd_two_mul_add_one _)] using hσ

theorem multiplicity_two (n : ℕ) (hn : 2 ≤ n) (k u v : ℕ) : mult (2*n) k u v = 2 := by
  classical
  let : NeZero n := ⟨by omega⟩
  have horder : 4*n = 2*(2*n) := by omega
  let : NeZero ((2*(2*n) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  let : IsCyclotomicExtension {2*(2*n)} ℚ (K (2*n)) :=
    CyclotomicField.isCyclotomicExtension _ _
  let : IsCyclotomicExtension {4*n} ℚ (K (2*n)) := by rw [horder]; infer_instance
  have hz : IsPrimitiveRoot (root (2*n)) (4*n) := by
    rw [horder]
    simp only [root, dif_neg (show 2*n ≠ 0 by omega)]
    exact IsCyclotomicExtension.zeta_spec _ _ _
  obtain ⟨σ, hs⟩ := exists_sign_automorphism n _ _ hz
  simp [mult, extra_impossible hs]

end A165217Proof

open A165217Proof OMA.S_oeis_a165217

theorem OMA.S_oeis_a165217.main : ∀ n : ℕ, 2 ≤ n →
    a (2 * n) =
      (2 * (n : ℚ) - 1) * (4 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 + 6 * n - 3) / 3 := by
  intro n hn
  simp only [a, multiplicity_two n hn, Nat.cast_ofNat]
  rw [show (1 / (2 : ℚ) + 1 / 2) = 1 by norm_num]
  rw [sum_crossings]
  push_cast
  ring
