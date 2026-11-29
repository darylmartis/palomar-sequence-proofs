module

public import KingsProof.Game

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Small
open OMA.S_oeis_a334559

def smallPos (n : ℕ) (xs : List ℕ) (k : ℕ) : Option (ℤ × ℤ) :=
  let v := (xs[k]?).getD 0
  if v = 0 then none else some (((v - 1) / n : ℕ), ((v - 1) % n : ℕ))

theorem smallPos_out {n k : ℕ} {xs : List ℕ} (h : xs.length ≤ k) :
    smallPos n xs k = none := by
  simp [smallPos, List.getElem?_eq_none h]

theorem smallStep_out {n t k : ℕ} {p : ℕ → Option (ℤ × ℤ)}
    (hn : 0 < n) (hk : n^2 < k) : step n p t k = p k := by
  have hi : t % n^2 + 1 ≤ n^2 := Nat.mod_lt t (by positivity) 
  unfold step
  cases he : p (t % n^2+1) with
  | none => rfl
  | some q =>
    dsimp only
    let f := (Finset.Icc 1 (n^2)).filter (fun j => j ≠ t % n^2 + 1 ∧ near q (p j) = true)
    change (if f.Nonempty then Function.update (Function.update p (t % n^2 + 1)
      (p (f.sup id))) (f.sup id) none else p) k = p k
    by_cases hf : f.Nonempty
    · have hm : ((Finset.Icc 1 (n^2)).filter
          (fun j => j ≠ t % n^2 + 1 ∧ near q (p j) = true)).sup id ≤ n^2 := by
        apply Finset.sup_le
        intro j hj
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      have hm' : k ≠ f.sup id := Nat.ne_of_gt (lt_of_le_of_lt hm hk)
      have hi' : k ≠ t % n^2 + 1 := by omega
      simp [hf, Function.update_of_ne, hm', hi']
    · simp [hf]

theorem smallStep_eq {n t : ℕ} {xs ys : List ℕ} (hn : 0 < n)
    (hx : xs.length ≤ n^2+1) (hy : ys.length ≤ n^2+1)
    (hc : ∀ k : Fin (n^2+1), step n (smallPos n xs) t k = smallPos n ys k) :
    step n (smallPos n xs) t = smallPos n ys := by
  funext k
  by_cases hk : k < n^2+1
  · exact hc ⟨k,hk⟩
  · rw [smallStep_out hn (by omega), smallPos_out (by omega : xs.length ≤ k),
        smallPos_out (by omega : ys.length ≤ k)]

theorem smallInit_eq {n : ℕ} {xs : List ℕ} (hx : xs.length ≤ n^2+1)
    (hc : ∀ k : Fin (n^2+1), init n k = smallPos n xs k) :
    init n = smallPos n xs := by
  funext k
  by_cases hk : k < n^2+1
  · exact hc ⟨k,hk⟩
  · have h : ¬ k ≤ n^2 := by omega
    simp [init, h, smallPos_out (by omega : xs.length ≤ k)]

theorem small_stable {n t₀ : ℕ} {xs : List ℕ}
    (hpos : state n t₀ = smallPos n xs)
    (hstep : ∀ r : Fin (n^2), step n (smallPos n xs) r = smallPos n xs)
    (hn : 0 < n)
    (hmax : maxAlive n (smallPos n xs) = a n) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  refine ⟨t₀, ?_⟩
  intro t ht
  suffices h : state n t = smallPos n xs by simpa only [h] using hmax
  induction t, ht using Nat.le_induction with
  | base => exact hpos
  | succ t ht ih =>
    rw [state, ih]
    have hh := hstep ⟨t % n^2, Nat.mod_lt _ (by positivity)⟩
    simpa only [step, Nat.mod_mod] using hh


theorem smallCertificate {n T : ℕ} (p : ℕ → List ℕ) (hn : 0 < n)
    (hlen : ∀ u : Fin (T+1), (p u).length ≤ n^2+1)
    (hinit : ∀ k : Fin (n^2+1), init n k = smallPos n (p 0) k)
    (hsteps : ∀ u : Fin T, ∀ k : Fin (n^2+1),
      step n (smallPos n (p u)) u k = smallPos n (p (u+1)) k)
    (hfinal : ∀ r : Fin (n^2), ∀ k : Fin (n^2+1),
      step n (smallPos n (p T)) r k = smallPos n (p T) k)
    (hmax : maxAlive n (smallPos n (p T)) = a n) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  have h : ∀ u ≤ T, state n u = smallPos n (p u) := by
    intro u hu
    induction u with
    | zero => exact smallInit_eq (hlen ⟨0,by omega⟩) hinit
    | succ u ih =>
      rw [state, ih (by omega)]
      exact smallStep_eq hn (hlen ⟨u,by omega⟩) (hlen ⟨u+1,by omega⟩)
        (hsteps ⟨u,by omega⟩)
  exact small_stable (h T le_rfl) (fun r =>
    smallStep_eq hn (hlen ⟨T,by omega⟩) (hlen ⟨T,by omega⟩) (hfinal r)) hn hmax

def smallTable1 : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase1 : ∃ T, ∀ t ≥ T, maxAlive 1 (state 1 t) = a 1 := by
  apply smallCertificate (T := 0) smallTable1 <;> decide

def smallTable2 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4]
  | 1 => [0, 4, 2, 3, 0]
  | 2 => [0, 4, 3, 0, 0]
  | 3 => [0, 4, 3, 0, 0]
  | 4 => [0, 4, 3, 0, 0]
  | 5 => [0, 3, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase2 : ∃ T, ∀ t ≥ T, maxAlive 2 (state 2 t) = a 2 := by
  apply smallCertificate (T := 5) smallTable2 <;> decide

def smallTable3 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => [0, 5, 2, 3, 4, 0, 6, 7, 8, 9]
  | 2 => [0, 5, 6, 3, 4, 0, 0, 7, 8, 9]
  | 3 => [0, 5, 0, 6, 4, 0, 0, 7, 8, 9]
  | 4 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 5 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 6 => [0, 5, 0, 6, 8, 0, 0, 7, 0, 9]
  | 7 => [0, 5, 0, 6, 0, 0, 0, 8, 0, 9]
  | 8 => [0, 5, 0, 6, 0, 0, 0, 8, 0, 9]
  | 9 => [0, 5, 0, 6, 0, 0, 0, 0, 0, 8]
  | 10 => [0, 8, 0, 6, 0, 0, 0, 0, 0, 0]
  | 11 => [0, 8, 0, 6, 0, 0, 0, 0, 0, 0]
  | 12 => [0, 0, 0, 8, 0, 0, 0, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase3 : ∃ T, ∀ t ≥ T, maxAlive 3 (state 3 t) = a 3 := by
  apply smallCertificate (T := 12) smallTable3 <;> decide

def smallTable4 : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 1 => [0, 6, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 2 => [0, 6, 7, 3, 4, 5, 0, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | 3 => [0, 6, 7, 8, 4, 5, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16]
  | 4 => [0, 6, 7, 0, 8, 5, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16]
  | 5 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 6 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 7 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 8 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 9, 0, 11, 12, 13, 14, 15, 16]
  | 9 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 11, 12, 13, 0, 15, 16]
  | 10 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 11, 12, 13, 0, 15, 16]
  | 11 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 16, 12, 13, 0, 15, 0]
  | 12 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 14, 0, 16, 15, 13, 0, 0, 0]
  | 13 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 14 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 15 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 16 => [0, 6, 7, 0, 8, 10, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 17 => [0, 10, 7, 0, 8, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 18 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 19 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 20 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 21 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 22 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 23 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 24 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 25 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 26 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 15, 14, 0, 0, 0]
  | 27 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 0, 0]
  | 28 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 0, 0]
  | 29 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 30 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 31 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 32 => [0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0]
  | 33 => [0, 15, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem smallCase4 : ∃ T, ∀ t ≥ T, maxAlive 4 (state 4 t) = a 4 := by
  apply smallCertificate (T := 33) smallTable4 <;> decide

theorem smallCases (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ T, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  interval_cases n
  · exact smallCase1
  · exact smallCase2
  · exact smallCase3
  · exact smallCase4

end OMA.Kings.Small
