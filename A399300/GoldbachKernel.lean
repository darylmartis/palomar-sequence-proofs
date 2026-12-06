import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace Goldbach399300

def accumulate (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, n => if n=0 then 1%m else
    let t:=accumulate a m fuel (n/2)
    (t*t*(if n%2=1 then a else 1))%m

def fast (a n m : ℕ) : ℕ := accumulate a m 128 n

theorem accumulate_cast (a m fuel n : ℕ) (bound : n<2^fuel) :
    (accumulate a m fuel n : ZMod m) = (a:ZMod m)^n := by
  induction fuel generalizing n with
  | zero =>
    have : n=0 := by simpa using bound
    simp [this,accumulate,ZMod.natCast_mod]
  | succ fuel ih =>
    rw [accumulate]
    by_cases hz : n=0
    · subst n
      simp [ZMod.natCast_mod]
    · rw [if_neg hz]
      rw [pow_succ] at bound
      have ht := ih (n/2) (by omega)
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ht]
      by_cases odd : n%2=1
      · simp only [odd, if_true, ←pow_add, ←pow_succ]
        congr 1
        omega
      · simp only [odd, if_false, Nat.cast_one, mul_one, ←pow_add]
        congr 1
        omega

structure Entry where
  p : ℕ
  g : ℕ
  fs : List ℕ

def good (known : List ℕ) (e : Entry) : Bool :=
  decide (1 < e.p ∧ e.p < 2^128) && decide (e.fs.prod = e.p-1) &&
    e.fs.all (fun q => decide (q ∈ known)) &&
    decide ((fast e.g (e.p-1) e.p : ZMod e.p) = 1) &&
    e.fs.all (fun q => decide ((fast e.g ((e.p-1)/q) e.p : ZMod e.p) ≠ 1))

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ x ∈ fs, x.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases (Nat.dvd_prime (hp f (by simp))).mp h with h|h
      · exact False.elim (hq.ne_one h)
      · simp [h]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hp x (by simp [hx])) h)

theorem good_sound (known : List ℕ) (e : Entry) (hk : ∀ q ∈ known, q.Prime)
    (he : good known e = true) : e.p.Prime := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
  obtain ⟨⟨⟨⟨⟨_,bound⟩,hf⟩,hs⟩,hg⟩,hn⟩ := he
  apply lucas_primality e.p (e.g:ZMod e.p)
  · exact (accumulate_cast _ _ 128 _ (by omega : e.p-1 < 2^128)).symm.trans hg
  · intro q hq hdiv
    rw [←hf] at hdiv
    have hmem:=factor_mem hq e.fs (fun x hx => hk x (hs x hx)) hdiv
    have small : (e.p-1)/q < 2^128 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [←accumulate_cast e.g e.p 128 _ small]
    exact hn q hmem

def chain (known : List ℕ) : List Entry → Bool
  | [] => true
  | e::es => good known e && chain (e.p::known) es

theorem chain_sound (known : List ℕ) (es : List Entry)
    (hk : ∀ q ∈ known, q.Prime) (h : chain known es=true) :
    ∀ q ∈ es.map Entry.p, q.Prime := by
  induction es generalizing known with
  | nil => simp
  | cons e es ih =>
    simp only [chain,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    have hp:=good_sound known e hk h1
    intro q hq
    simp only [List.map_cons,List.mem_cons] at hq
    rcases hq with rfl|hq
    · exact hp
    · apply ih (e.p::known) _ h2 q hq
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hp
      · exact hk z hz

structure Row where
  total : ℕ
  target : ℕ
  members : List ℕ
  divisors : List ℕ

def testAt (known : List ℕ) (r : Row) (s : ℕ) : Bool :=
  if s.Prime ∧ 2*s ≤ r.total then
    if s ∈ r.members then decide (r.total-s ∈ known)
    else r.divisors.any (fun d => decide (1<d ∧ d<r.total-s ∧ (r.total-s)%d=0))
  else decide (s ∉ r.members)

def rowTest (known : List ℕ) (r : Row) : Bool :=
  (List.range (r.target+1)).all (testAt known r) && r.members.all (fun s => decide (s≤r.target))

def goldbach (n q : ℕ) : Finset ℕ :=
  (Finset.range (q+1)).filter (fun s => s.Prime ∧ 2*s ≤ n ∧ (n-s).Prime)

theorem row_sound (known : List ℕ) (r : Row) (hk : ∀ q ∈ known, q.Prime)
    (h : rowTest known r=true) : goldbach r.total r.target = r.members.toFinset := by
  simp only [rowTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  ext s
  simp only [goldbach,Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
  by_cases hr : s<r.target+1
  · have hc := h.1 s (List.mem_range.mpr hr)
    by_cases hs : s.Prime ∧ 2*s ≤ r.total
    · by_cases hm : s ∈ r.members
      · simp [testAt,hs,hm] at hc
        exact ⟨fun _ => hm, fun _ => ⟨hr,hs.1,hs.2,hk _ hc⟩⟩
      · have hh : (r.divisors.any fun d => decide (1<d ∧ d<r.total-s ∧ (r.total-s)%d=0))=true := by
          simpa [testAt,hs,hm] using hc
        obtain ⟨d,_,hv⟩ := List.any_eq_true.mp hh
        obtain ⟨hd,hlt,hmod⟩ := of_decide_eq_true hv
        constructor
        · rintro ⟨_,_,_,hp⟩
          have ha := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod)
          omega
        · exact fun x => (hm x).elim
    · simp [testAt,hs] at hc
      exact ⟨fun ⟨_,hp,hl,_⟩ => (hs ⟨hp,hl⟩).elim, fun hm => (hc hm).elim⟩
  · exact ⟨fun x => (hr x.1).elim,fun hm => (hr (by have := h.2 s hm; omega)).elim⟩

def attains (n k q : ℕ) : Prop :=
  Even n ∧ q ∈ goldbach n q ∧ (goldbach n q).card=k

end Goldbach399300
