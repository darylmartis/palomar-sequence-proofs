module

public import KingsProof.Trace

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

theorem final_live (n r c : ℤ) :
    (position n 4 1 1 r c).isSome = true ↔ dead n 4 1 1 r c = false := by
  unfold position
  cases dead n 4 1 1 r c <;> simp

theorem final_dead (n r c : ℤ) : dead n 4 1 1 r c = true ↔
    (inBoard n (r - 1) (c - 1) = true ∧ downRight n (r - 1) (c - 1) = true) ∨
    (inBoard n r (c + 1) = true ∧ rightEdge n r (c + 1) = true) ∨
    (inBoard n (r - 1) (c + 1) = true ∧ penultimateEdge n (r - 1) (c + 1) = true) ∨
    (inBoard n (r + 1) c = true ∧ bottomRight n (r + 1) c = true) ∨
    (inBoard n r (c + 2) = true ∧ bottomLeft n r (c + 2) = true) ∨
    (inBoard n (r + 1) (c + 2) = true ∧ bottomCorner n (r + 1) (c + 2) = true) ∨
    (inBoard n (r - 1) c = true ∧ vertical n (r - 1) c = true) ∨
    (inBoard n (r - 2) (c - 2) = true ∧ bottomVertical n (r - 2) (c - 2) = true) ∨
    (inBoard n r (c - 1) = true ∧ horizontal n r (c - 1) = true) ∨
    (inBoard n r (c - 2) = true ∧ horizontalEnd n r (c - 2) = true) ∨
    (inBoard n r (c + 3) = true ∧ oddReturn n r (c + 3) = true) ∨
    (inBoard n r (c + 2) = true ∧ oddFinish n r (c + 2) = true) ∨
    (inBoard n (r + 2) c = true ∧ penultimateUp n (r + 2) c = true) ∨
    (inBoard n r (c - 3) = true ∧ penultimateRight n r (c - 3) = true) ∨
    (inBoard n r (c + 2) = true ∧ penultimateReturn n r (c + 2) = true) ∨
    (inBoard n r (c - 1) = true ∧ penultimateLeft n r (c - 1) = true) ∨
    (inBoard n (r + 3) (c + 2) = true ∧ bottomUp n (r + 3) (c + 2) = true) ∨
    (inBoard n (r + 1) (c - 2) = true ∧ bottomAdvance n (r + 1) (c - 2) = true) ∨
    (inBoard n (r - 3) c = true ∧ evenFinishFour n (r - 3) c = true) ∨
    (inBoard n (r - 2) (c - 2) = true ∧ evenFinishTwo n (r - 2) (c - 2) = true) := by
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true, before, decide_eq_true_eq, true_or, and_true,
    Int.reduceLT, or_assoc]
  

theorem winning_label_live {n : ℤ} (_hn : 5 ≤ n) :
    (position n 4 1 1 (W n).1 (W n).2).isSome = true := by
  rw [final_live, Bool.eq_false_iff]
  intro h
  rw [final_dead] at h
  simp only [W] at h
  split at h <;> try split at h
  all_goals
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
      omega

theorem winner_no_larger {n x y : ℤ} (hn : 5 ≤ n) (hxy : onI n x y)
    (hl : (position n 4 1 1 x y).isSome = true) : lexI (x,y) (W n) := by
  rw [final_live] at hl
  have h : ¬ dead n 4 1 1 x y = true := by simp [hl]
  rw [final_dead] at h
  simp only [not_or] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  dsimp [onI] at hxy
  unfold lexI W
  by_cases hodd : n % 2 = 1
  · simp only [hodd, if_true]
    by_contra hbad
    by_cases hw0 : y % 2 = 0
    · apply h0
      simp only [inBoard, downRight, decide_eq_true_eq]
      omega
    · by_cases hw1 : x = n
      · by_cases hw2 : y % 4 = 1
        · by_cases hw3 : y = n - 0
          · apply h7
            simp only [inBoard, bottomVertical, decide_eq_true_eq]
            omega
          · apply h4
            simp only [inBoard, bottomLeft, decide_eq_true_eq]
            omega
        · apply h7
          simp only [inBoard, bottomVertical, decide_eq_true_eq]
          omega
      · by_cases hw2 : y % 4 = 1
        · by_cases hw3 : y = n - 0
          · apply h0
            simp only [inBoard, downRight, decide_eq_true_eq]
            omega
          · apply h3
            simp only [inBoard, bottomRight, decide_eq_true_eq]
            omega
        · by_cases hw3 : y = n - 0
          · apply h0
            simp only [inBoard, downRight, decide_eq_true_eq]
            omega
          · by_cases hw4 : y = n - 2
            · apply h5
              simp only [inBoard, bottomCorner, decide_eq_true_eq]
              omega
            · apply h6
              simp only [inBoard, vertical, decide_eq_true_eq]
              omega
  · by_cases htwo : n % 4 = 2
    · simp only [hodd, htwo, if_false, if_true]
      by_contra hbad
      by_cases hw0 : y = n - 1
      · apply h2
        simp only [inBoard, penultimateEdge, decide_eq_true_eq]
        omega
      · apply h0
        simp only [inBoard, downRight, decide_eq_true_eq]
        omega
    · simp only [hodd, htwo, if_false]
      by_contra hbad
      by_cases hw0 : y % 2 = 0
      · apply h0
        simp only [inBoard, downRight, decide_eq_true_eq]
        omega
      · by_cases hw1 : y = n - 1
        · apply h2
          simp only [inBoard, penultimateEdge, decide_eq_true_eq]
          omega
        · apply h18
          simp only [inBoard, evenFinishFour, decide_eq_true_eq]
          omega

theorem boundaryWinner : WinnerClaim := by
  intro n x y hn hxy
  exact ⟨winning_label_live hn, winner_no_larger hn hxy⟩

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def onFinalSquare (n u v : ℤ) : Prop :=
  (v % 2 = 0 ∧ ((u % 2 = 0 ∧ u + 2 ≤ v) ∨ (u % 2 = 1 ∧ v < u)) ∧
     (n % 2 = 0 → u = n-1 → v ≤ n-4) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n) ∨
   (n % 2 = 0 ∧ u = n ∧ v = n-1)

def birthOnFinalSquare (n u v : ℤ) : Point :=
  if n % 2 = 0 ∧ u = n then (n-3,n-3)
  else if n % 2 = 0 ∧ u = n-1 then
    if v % 4 = 2 then (n,v+1) else (n-1,v-1)
  else if u % 2 = 0 then
    (u-1, if n % 2 = 1 ∧ v+1=n then n else v-2)
  else (u-2, if n % 2 = 1 ∧ u=n ∧ v+1=n then n else v-1)

def terminalShape (n r c : ℤ) : Prop :=
  let p := landing n 4 1 1 r c
  onFinalSquare n p.1 p.2 ∧ birthOnFinalSquare n p.1 p.2 = (r,c)

set_option maxHeartbeats 1000000 in
theorem terminalCase0 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : c ≤ r) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase1 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : r % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase2 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = true := by
      simp only [horizontal, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase3 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (_z1 : ¬ c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : r = n - 1) (z7 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))
    simp only [inBoard, penultimateLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase4 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (_z1 : ¬ c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : r = n - 1) (z7 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
    simp only [inBoard, penultimateRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase5 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : c = n - 0) (z6 : ¬ r = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    simp only [inBoard, horizontalEnd, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase6 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = true := by
      simp only [horizontalEnd, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase7 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ c ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inl ?_))
    simp only [inBoard, rightEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase8 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
    simp only [inBoard, oddReturn, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase9 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : r ≤ n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    simp only [inBoard, vertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase10 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    simp only [inBoard, bottomLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase11 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ c ≤ n - 4) (z7 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
    simp only [inBoard, evenFinishFour, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase12 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ c ≤ n - 4) (z7 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inl ?_)))
    simp only [inBoard, penultimateEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase13 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (_z5 : ¬ c % 4 = 1) (z6 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inl ?_)))
    simp only [inBoard, penultimateEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase14 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r - 1, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = true := by
      simp only [bottomUp, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase15 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : c % 4 = 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [inBoard, bottomRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase16 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    simp only [inBoard, bottomCorner, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase17 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : r % 2 = 0) (z3 : ¬ r ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    simp only [inBoard, vertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase18 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : r ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = false := by
      simp only [bottomVertical, decide_eq_false_iff_not]
      omega
    have g13 : vertical n r c = true := by
      simp only [vertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase19 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : r = n - 1) (z7 : c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))))))))))))
    simp only [inBoard, evenFinishTwo, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase20 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c = n - 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [inBoard, bottomRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase21 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 3, c + 2) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = true := by
      simp only [evenFinishFour, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase22 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : ¬ c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    simp only [inBoard, bottomUp, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase23 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : c ≤ n - 4) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = true := by
      simp only [penultimateUp, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase24 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c ≤ n - 4) (z8 : n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))
    simp only [inBoard, bottomAdvance, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase25 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : r = n - 1) (z7 : ¬ c ≤ n - 4) (z8 : ¬ n % 4 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))
    simp only [inBoard, penultimateReturn, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase26 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 3, c + 2) := by
    have g0 : evenFinishTwo n r c = true := by
      simp only [evenFinishTwo, decide_eq_true_eq]
      omega
    simp [landing, before, g0]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase27 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : n % 2 = 0) (z5 : ¬ c % 4 = 1) (z6 : ¬ r = n - 1) (z7 : ¬ c = n - 3) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))
    simp only [inBoard, penultimateUp, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase28 (n r c : ℤ) (hn : 5 ≤ n) (_hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (_z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : c % 4 = 1) (z7 : c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at _hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    simp only [inBoard, bottomVertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase29 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (_z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : c % 4 = 1) (z7 : ¬ c = n - 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    simp only [inBoard, bottomLeft, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase30 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (_z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : r = n - 0) (z6 : ¬ c % 4 = 1) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    simp only [inBoard, bottomVertical, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase31 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : c % 4 = 1) (z7 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
    simp only [inBoard, oddFinish, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase32 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : c % 4 = 1) (z7 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = true := by
      simp only [bottomVertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase33 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : ¬ c % 4 = 1) (z7 : c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
    simp only [inBoard, oddFinish, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase34 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ r ≤ n - 4) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 0) (z6 : ¬ c % 4 = 1) (z7 : ¬ c = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c + 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = false := by
      simp only [oddReturn, decide_eq_false_iff_not]
      omega
    have g10 : horizontalEnd n r c = false := by
      simp only [horizontalEnd, decide_eq_false_iff_not]
      omega
    have g11 : horizontal n r c = false := by
      simp only [horizontal, decide_eq_false_iff_not]
      omega
    have g12 : bottomVertical n r c = false := by
      simp only [bottomVertical, decide_eq_false_iff_not]
      omega
    have g13 : vertical n r c = true := by
      simp only [vertical, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase35 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (_z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : r % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inl ?_)
    simp only [inBoard, downRight, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase36 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : c ≤ n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    simp only [inBoard, horizontal, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase37 (n r c : ℤ) (_hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : n % 2 = 0) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  exfalso
  have h : dead n 4 1 1 r c = true := by
    apply (final_dead _ _ _).2
    refine (Or.inr (Or.inl ?_))
    simp only [inBoard, rightEdge, decide_eq_true_eq]
    omega
  simp [ha] at h

set_option maxHeartbeats 1000000 in
theorem terminalCase38 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (_z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : r = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 2, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = true := by
      simp only [oddFinish, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

set_option maxHeartbeats 1000000 in
theorem terminalCase39 (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (_ha : dead n 4 1 1 r c = false)
    (z0 : ¬ c % 2 = 0) (z1 : ¬ c ≤ r) (z2 : ¬ r % 2 = 0) (z3 : ¬ c ≤ n - 2) (z4 : ¬ n % 2 = 0) (z5 : ¬ r = n - 2) :
    terminalShape n r c := by
  dsimp [onI] at hxy
  have he : landing n 4 1 1 r c = (r + 1, c - 1) := by
    have g0 : evenFinishTwo n r c = false := by
      simp only [evenFinishTwo, decide_eq_false_iff_not]
      omega
    have g1 : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]
      omega
    have g2 : bottomAdvance n r c = false := by
      simp only [bottomAdvance, decide_eq_false_iff_not]
      omega
    have g3 : bottomUp n r c = false := by
      simp only [bottomUp, decide_eq_false_iff_not]
      omega
    have g4 : penultimateLeft n r c = false := by
      simp only [penultimateLeft, decide_eq_false_iff_not]
      omega
    have g5 : penultimateReturn n r c = false := by
      simp only [penultimateReturn, decide_eq_false_iff_not]
      omega
    have g6 : penultimateRight n r c = false := by
      simp only [penultimateRight, decide_eq_false_iff_not]
      omega
    have g7 : penultimateUp n r c = false := by
      simp only [penultimateUp, decide_eq_false_iff_not]
      omega
    have g8 : oddFinish n r c = false := by
      simp only [oddFinish, decide_eq_false_iff_not]
      omega
    have g9 : oddReturn n r c = true := by
      simp only [oddReturn, decide_eq_true_eq]
      omega
    simp [landing, before, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  simp only [terminalShape, he, onFinalSquare, birthOnFinalSquare]
  constructor
  · omega
  · repeat' split
    all_goals simp only [Prod.mk.injEq]
    all_goals omega

theorem terminalCorrect (n r c : ℤ) (hn : 5 ≤ n) (hxy : onI n r c) (ha : dead n 4 1 1 r c = false) :
    terminalShape n r c := by
  by_cases z0 : c % 2 = 0
  · by_cases z1 : c ≤ r
    · exact terminalCase0 n r c hn hxy ha z0 z1
    · by_cases z2 : r % 2 = 0
      · exact terminalCase1 n r c hn hxy ha z0 z1 z2
      · by_cases z3 : c ≤ n - 4
        · exact terminalCase2 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c = n - 0
            · by_cases z6 : r = n - 1
              · by_cases z7 : n % 4 = 0
                · exact terminalCase3 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase4 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · exact terminalCase5 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
            · exact terminalCase6 n r c hn hxy ha z0 z1 z2 z3 z4 z5
          · by_cases z5 : c = n - 1
            · exact terminalCase7 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · exact terminalCase8 n r c hn hxy ha z0 z1 z2 z3 z4 z5
  · by_cases z1 : c ≤ r
    · by_cases z2 : r % 2 = 0
      · by_cases z3 : r ≤ n - 2
        · exact terminalCase9 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c % 4 = 1
            · by_cases z6 : c ≤ n - 4
              · exact terminalCase10 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · by_cases z7 : n % 4 = 0
                · exact terminalCase11 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase12 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
            · by_cases z6 : c = n - 1
              · exact terminalCase13 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · exact terminalCase14 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
          · by_cases z5 : c % 4 = 1
            · exact terminalCase15 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · by_cases z6 : c = n - 2
              · exact terminalCase16 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
              · exact terminalCase17 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
      · by_cases z3 : r ≤ n - 4
        · exact terminalCase18 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · by_cases z5 : c % 4 = 1
            · by_cases z6 : r = n - 1
              · by_cases z7 : c = n - 1
                · exact terminalCase19 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase20 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · by_cases z7 : c = n - 3
                · exact terminalCase21 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase22 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
            · by_cases z6 : r = n - 1
              · by_cases z7 : c ≤ n - 4
                · exact terminalCase23 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · by_cases z8 : n % 4 = 0
                  · exact terminalCase24 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7 z8
                  · exact terminalCase25 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7 z8
              · by_cases z7 : c = n - 3
                · exact terminalCase26 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase27 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
          · by_cases z5 : r = n - 0
            · by_cases z6 : c % 4 = 1
              · by_cases z7 : c = n - 0
                · exact terminalCase28 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase29 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · exact terminalCase30 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6
            · by_cases z6 : c % 4 = 1
              · by_cases z7 : c = n - 2
                · exact terminalCase31 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase32 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
              · by_cases z7 : c = n - 2
                · exact terminalCase33 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
                · exact terminalCase34 n r c hn hxy ha z0 z1 z2 z3 z4 z5 z6 z7
    · by_cases z2 : r % 2 = 0
      · exact terminalCase35 n r c hn hxy ha z0 z1 z2
      · by_cases z3 : c ≤ n - 2
        · exact terminalCase36 n r c hn hxy ha z0 z1 z2 z3
        · by_cases z4 : n % 2 = 0
          · exact terminalCase37 n r c hn hxy ha z0 z1 z2 z3 z4
          · by_cases z5 : r = n - 2
            · exact terminalCase38 n r c hn hxy ha z0 z1 z2 z3 z4 z5
            · exact terminalCase39 n r c hn hxy ha z0 z1 z2 z3 z4 z5

theorem distinctFinalSquares {n u v a b : ℤ} (_hn : 5 ≤ n)
    (h : onFinalSquare n u v) (h' : onFinalSquare n a b)
    (hy : |a-u| ≤ 1) (hx : |b-v| ≤ 1) : u = a ∧ v = b := by
  rw [abs_le] at hy hx
  unfold onFinalSquare at h h'
  omega

theorem boundarySeparated : SeparatedClaim := by
  intro n r c x y hn hrc hxy hne
  by_cases hA : dead n 4 1 1 r c = true
  · simp [position, hA, touch]
  by_cases hB : dead n 4 1 1 x y = true
  · have ha := Bool.eq_false_iff.mpr hA
    simp [position, ha, hB, touch]
  have ha := Bool.eq_false_iff.mpr hA
  have hb := Bool.eq_false_iff.mpr hB
  intro ht
  simp only [position, ha, hb, Bool.false_eq_true, ↓reduceIte, touch] at ht
  obtain ⟨a1,a2⟩ := terminalCorrect n r c hn hrc ha
  obtain ⟨b1,b2⟩ := terminalCorrect n x y hn hxy hb
  obtain ⟨h1,h2⟩ := distinctFinalSquares hn a1 b1 ht.1 ht.2
  exact hne (b2.symm.trans (by rw [← h1, ← h2, a2]))


theorem gapThirdMover {n x y : ℤ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    (hxy : onI n x y) (hne : (x,y) ≠ (n-3,n-3)) :
    ¬ touch (position n 4 1 1 x y) (some (n-1,n-2)) := by
  by_cases hd : dead n 4 1 1 x y = true
  · simp [position, hd, touch]
  have ha := Bool.eq_false_iff.mpr hd
  intro ht
  let p := landing n 4 1 1 x y
  have ht' : |(n-1)-p.1| ≤ 1 ∧ |(n-2)-p.2| ≤ 1 := by
    simpa only [position, ha, Bool.false_eq_true, ↓reduceIte, touch, p] using ht
  rcases ht' with ⟨h1,h2⟩
  rw [abs_le] at h1 h2
  obtain ⟨hp, hbirth⟩ := terminalCorrect n x y hn hxy ha
  change onFinalSquare n p.1 p.2 at hp
  have hu : p.1 = n := by unfold onFinalSquare at hp; omega
  change birthOnFinalSquare n p.1 p.2 = (x,y) at hbirth
  apply hne
  simpa [birthOnFinalSquare, heven, hu] using hbirth.symm

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def mover3 (n : ℤ) : Point := (n-3,n-3)
def victim3 (n : ℤ) : Point := if n % 4 = 0 then (n,n-3) else (n-1,n-1)

theorem third_congr {n s r c t i j x y : ℤ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (clock : n%2 = 0 → ((x,y) = mover3 n ∨ (x,y) = victim3 n) →
      before 3 (n-3) (n-3) s r c = before 3 (n-3) (n-3) t i j) :
    position n s r c x y = position n t i j x y := by
  have early (q a b : ℤ) (hq : q ≤ 2) : before q a b s r c = before q a b t i j := by
    simp only [before,show q < s by omega,show q < t by omega,true_or]
  have clocks {a b : ℤ} (h : a+3=n ∧ b+3=n ∧ n%2=0)
      (hx : (x,y) = mover3 n ∨ (x,y) = victim3 n) :
      before 3 a b s r c = before 3 a b t i j := by
    rw [show a = n-3 by omega,show b = n-3 by omega]
    exact clock h.2.2 hx
  have c4 (h : evenFinishFour n (x-3) y = true) :
      before 3 (x-3) y s r c = before 3 (x-3) y t i j := by
    simp only [evenFinishFour,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inr ?_)
    simp only [victim3,h.1,if_true,Prod.mk.injEq]
    omega
  have c2 (h : evenFinishTwo n (x-2) (y-2) = true) :
      before 3 (x-2) (y-2) s r c = before 3 (x-2) (y-2) t i j := by
    simp only [evenFinishTwo,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inr ?_)
    simp only [victim3,if_neg (by omega : n%4 ≠ 0),Prod.mk.injEq]
    omega
  have mover (h : evenFinishFour n x y = true ∨ evenFinishTwo n x y = true) :
      before 3 x y s r c = before 3 x y t i j := by
    simp only [evenFinishFour,evenFinishTwo,decide_eq_true_eq] at h
    apply clocks ⟨by omega,by omega,by omega⟩ (Or.inl ?_)
    simp only [mover3,Prod.mk.injEq]
    omega
  have gate (u v l r' : Bool) (h : v = true → l=r') :
      (u && v && l) = (u && v && r') := by
    cases v <;> simp_all
  have guard (v l r' : Bool) (h : v = true → l=r') :
      (v = true ∧ l = true) ↔ (v = true ∧ r' = true) := by
    cases v <;> simp_all
  have hd : dead n s r c x y = dead n t i j x y := by
    simp only [dead,early 1 _ _ (by decide),early 2 _ _ (by decide),
      gate _ _ _ _ c4, gate _ _ _ _ c2]
  have hl : landing n s r c x y = landing n t i j x y := by
    simp only [landing,early 1 _ _ (by decide),early 2 _ _ (by decide),
      guard _ _ _ (fun h => mover (Or.inl h)),guard _ _ _ (fun h => mover (Or.inr h))]
  simp only [position,hd,hl]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem gapThirdDest {n x y : ℤ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    (hxy : onI n x y) (hne : (x,y) ≠ mover3 n) :
    ¬ touch (position n 4 1 1 x y) (some (n,n-1)) := by
  by_cases hd : dead n 4 1 1 x y = true
  · simp [position, hd, touch]
  have ha := Bool.eq_false_iff.mpr hd
  intro ht
  let p := landing n 4 1 1 x y
  have ht' : |n-p.1| ≤ 1 ∧ |(n-1)-p.2| ≤ 1 := by
    simpa only [position, ha, Bool.false_eq_true, ↓reduceIte, touch, p] using ht
  rcases ht' with ⟨h1,h2⟩
  rw [abs_le] at h1 h2
  obtain ⟨hp,hbirth⟩ := terminalCorrect n x y hn hxy ha
  change onFinalSquare n p.1 p.2 at hp
  have hu : p.1 = n := by unfold onFinalSquare at hp; omega
  change birthOnFinalSquare n p.1 p.2 = (x,y) at hbirth
  apply hne
  simpa [birthOnFinalSquare, mover3, heven, hu] using hbirth.symm

theorem thirdMoverHasEvent {n r c : ℤ} (heven : n%2 = 0) (hm : (r,c) = mover3 n) :
    capture n 3 r c ≠ none := by
  simp only [mover3, Prod.mk.injEq] at hm
  by_cases h4 : n%4 = 0
  · have hg : evenFinishFour n r c = true := by
      simp only [evenFinishFour, decide_eq_true_eq]; omega
    simp [capture, hg]
  · have hf : evenFinishFour n r c = false := by
      simp only [evenFinishFour, decide_eq_false_iff_not]; omega
    have hg : evenFinishTwo n r c = true := by
      simp only [evenFinishTwo, decide_eq_true_eq]; omega
    simp [capture, hf, hg]

theorem passThirdCore {n r c x y : ℤ} (hn : 5 ≤ n) (hrc : onI n r c) (hxy : onI n x y)
    (hp : capture n 3 r c = none)
    (source : n%2 = 0 → position n 3 (n-3) (n-3) (n-3) (n-3) = some (n-1,n-2))
    (target : n%2 = 0 →
      position n 3 (n-3) (n-3) (victim3 n).1 (victim3 n).2 = some (n,n-1)) :
    ¬ adjacent n 3 r c x y := by
  rintro ⟨hneq, ht⟩
  have endGame
      (h : n%2 = 0 → before 3 (n-3) (n-3) 3 r c = true) :
      ∀ u v, position n 3 r c u v = position n 4 1 1 u v := by
    intro u v
    apply third_congr (by decide) (by decide)
    intro hn' _
    rw [h hn']
    simp [before]
  have hs := boundarySeparated n r c x y hn hrc hxy hneq
  by_cases he : n%2 = 0
  · by_cases ha : before 3 (n-3) (n-3) 3 r c = true
    · rw [endGame (fun _ => ha) r c, endGame (fun _ => ha) x y] at ht
      exact hs ht
    have hm : (r,c) ≠ mover3 n := fun eq => thirdMoverHasEvent he eq hp
    have hv : (r,c) ≠ victim3 n := by
      intro hv
      apply ha
      simp only [before, decide_eq_true_eq]
      refine Or.inr ⟨True.intro, Or.inl ?_⟩
      have hx := congrArg Prod.fst hv
      unfold victim3 at hx
      split at hx <;> dsimp at hx <;> omega
    have ordinary (u v : ℤ) (h₁ : (u,v) ≠ mover3 n) (h₂ : (u,v) ≠ victim3 n) :
        position n 3 r c u v = position n 4 1 1 u v := by
      apply third_congr (by decide) (by decide)
      intro _ hk
      exact False.elim (hk.elim h₁ h₂)
    have early (u v : ℤ) : position n 3 r c u v = position n 3 (n-3) (n-3) u v := by
      apply third_congr (by decide) (by decide)
      intro _ _
      rw [Bool.eq_false_iff.mpr ha]
      simp [before]
    rw [ordinary r c hm hv] at ht
    by_cases hm' : (x,y) = mover3 n
    · rcases Prod.mk.inj hm' with ⟨hx,hy⟩
      rw [early x y, hx, hy, source he] at ht
      exact gapThirdMover hn he hrc hm ht
    by_cases hv' : (x,y) = victim3 n
    · have hx := congrArg Prod.fst hv'
      have hy := congrArg Prod.snd hv'
      change x = (victim3 n).1 at hx
      change y = (victim3 n).2 at hy
      rw [early x y, hx, hy, target he] at ht
      exact gapThirdDest hn he hrc hm ht
    rw [ordinary x y hm' hv'] at ht
    exact hs ht
  · rw [endGame (fun a => False.elim (he a)) r c,
        endGame (fun a => False.elim (he a)) x y] at ht
    exact hs ht

end OMA.Kings.Trace
