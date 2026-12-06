import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace MaxDigitCover

def Extra (k b : ℕ) : Prop := 3 ≤ b ∧ b ≤ k ∧ b-1 ∈ Nat.digits b k
def TwoExtra (k : ℕ) : Prop := ∃ b c, b ≠ c ∧ Extra k b ∧ Extra k c
def Covers (x y : ℕ) : Prop := ∀ k, x ≤ k → k < y → TwoExtra k

theorem covers_join {x y z : ℕ} (h₁ : Covers x y) (h₂ : Covers y z) : Covers x z := by
  intro k hx hz
  by_cases h : k < y
  · exact h₁ k hx h
  · exact h₂ k (by omega) hz

private theorem mem_getD (l : List ℕ) (i : ℕ) (h : l.getD i 0 ≠ 0) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD] at *
  cases he : l[i]? with
  | none => simp [he] at h
  | some d => simpa [he] using List.mem_of_getElem? he

private theorem band {x k b i : ℕ} (hb : 3 ≤ b) (hk : x ≤ k)
    (h : x/b^i%b = b-1) (hy : k < (x/b^i+1)*b^i) : b-1 ∈ Nat.digits b k := by
  have hp : 0 < b^i := pow_pos (by omega) _
  have hu := (Nat.div_lt_iff_lt_mul hp).mpr hy
  have hl : x/b^i ≤ k/b^i := Nat.div_le_div_right hk
  have hh : k/b^i = x/b^i := by omega
  have hdig : (Nat.digits b k).getD i 0 = b-1 := by
    rw [Nat.getD_digits _ _ (by omega),hh,h]
  have := mem_getD (Nat.digits b k) i (by rw [hdig]; omega)
  rwa [hdig] at this

def hop (x r : ℕ) : ℕ :=
  let b := r % 1048576
  let i := r / 1048576 % 4096
  let c := r / 4294967296 % 1048576
  let j := r / 4503599627370496 % 4096
  let u := b^i
  let v := c^j
  if 3≤b ∧ b≤x ∧ 3≤c ∧ c≤x ∧ b≠c ∧ x/u%b=b-1 ∧ x/v%c=c-1 then
    min ((x/u+1)*u) ((x/v+1)*v)
  else x

theorem hop_sound (x r : ℕ) : Covers x (hop x r) := by
  intro k hx hy
  unfold hop at hy
  dsimp only at hy
  split at hy
  next h =>
    rcases h with ⟨hb,hbx,hc,hcx,hbc,hd,he⟩
    obtain ⟨hu,hv⟩ := lt_min_iff.mp hy
    exact ⟨_,_,hbc,⟨hb,le_trans hbx hx,band hb hx hd hu⟩,
      ⟨hc,le_trans hcx hx,band hc hx he hv⟩⟩
  next => omega

def block : ℕ → ℕ → ℕ → ℕ
  | 0,x,_ => x
  | n+1,x,z => block n (hop x (z%18446744073709551616)) (z/18446744073709551616)

theorem block_sound (n x z : ℕ) : Covers x (block n x z) := by
  induction n generalizing x z with
  | zero => intro k h h'; simp [block] at h'; omega
  | succ n ih => exact covers_join (hop_sound _ _) (ih _ _)

def walk : List ℕ → ℕ → ℕ
  | [],x => x
  | z::zs,x => walk zs (block 32 x z)

theorem walk_sound (zs : List ℕ) (x : ℕ) : Covers x (walk zs x) := by
  induction zs generalizing x with
  | nil => intro k h h'; simp [walk] at h'; omega
  | cons z zs ih => exact covers_join (block_sound _ _ _) (ih _)

end MaxDigitCover
