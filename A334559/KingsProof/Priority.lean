module

public import KingsProof.Trace

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

theorem priorityAlive0 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive1 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive2 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive3 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive4 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive5 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive6 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive7 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive8 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive9 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 2) = true ∧ horizontalEnd n x (y - 2) = true ∧ before 2 x (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive10 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 3) = true ∧ oddReturn n x (y + 3) = true ∧ before 2 x (y + 3) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive11 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ oddFinish n x (y + 2) = true ∧ before 2 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive12 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 2) y = true ∧ penultimateUp n (x + 2) y = true ∧ before 2 (x + 2) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive13 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive14 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive15 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive16 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 3) (y + 2) = true ∧ bottomUp n (x + 3) (y + 2) = true ∧ before 2 (x + 3) (y + 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive17 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x + 1) (y - 2) = true ∧ bottomAdvance n (x + 1) (y - 2) = true ∧ before 2 (x + 1) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive18 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 3) y = true ∧ evenFinishFour n (x - 3) y = true ∧ before 3 (x - 3) y t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

theorem priorityAlive19 (n t r c x y : ℤ) (hd : dead n t r c x y = false) :
    ¬ (inBoard n (x - 2) (y - 2) = true ∧ evenFinishTwo n (x - 2) (y - 2) = true ∧ before 3 (x - 2) (y - 2) t r c = true) := by
  rintro ⟨h1,h2,h3⟩
  simp [dead,h1,h2,h3] at hd

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf0_0 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c + 1)))
    (dist : touch (some (r, c)) (some (x, y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxRecDepth 6000 in
theorem downRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : downRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r + 1), (c + 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf0_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf0_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf0_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf0_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf0_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf0_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf0_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf0_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf0_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf0_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf0_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf0_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf0_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf0_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf0_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf0_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf0_4 n r c x y hh dist
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf0_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf0_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf0_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf0_0 n r c x y hh dist

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_4 (n r c x y : ℤ)
    (hg : rightEdge n r c = true)
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [before, rightEdge, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_1 (n r c x y : ℤ)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf1_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : rightEdge n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 1)))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, rightEdge, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem rightEdgePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : rightEdge n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) (r, (c - 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf1_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf1_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf1_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf1_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf1_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf1_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf1_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf1_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf1_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf1_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf1_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf1_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf1_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf1_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf1_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf1_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf1_4 n r c x y hg m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf1_3 n r c x y hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf1_2 n r c x y hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf1_1 n r c x y hne hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf1_0 n r c x y hj hg hne hh dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf2_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateEdge n r c = true)
    (hh : ¬ lexI (x,y) ((r + 1), (c - 1)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem penultimateEdgePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateEdge n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r + 1), (c - 1)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf2_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf2_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf2_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf2_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf2_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf2_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf2_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf2_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf2_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf2_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf2_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf2_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf2_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf2_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf2_6 n r c x y hh m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf2_5 n r c x y hh m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf2_4 n r c x y hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf2_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf2_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf2_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf2_0 n r c x y hj hg hh (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_6 (n r c x y : ℤ)
    (hi : onI n r c)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_5 (n r c x y : ℤ)
    (hi : onI n r c)
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_4 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_3 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_2 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), c))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_1 (n r c x y : ℤ)
    (hg : bottomRight n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), c))
    (dist : touch (some (r, c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, downRight, bottomRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf3_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomRight n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, c)) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 1 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r - 1), c) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf3_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf3_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf3_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf3_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf3_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf3_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf3_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf3_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf3_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf3_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf3_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf3_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf3_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf3_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf3_6 n r c x y hi m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf3_5 n r c x y hi dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf3_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf3_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf3_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf3_1 n r c x y hg hh dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf3_0 n r c x y hj hg hne dist m0 (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_6 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomCorner, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_5 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_4 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateEdge, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_2 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_1 (n r c x y : ℤ)
    (hg : bottomLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf4_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomLeft n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, bottomLeft, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomLeftPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomLeft n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf4_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf4_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf4_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf4_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf4_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf4_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf4_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf4_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf4_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf4_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf4_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf4_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf4_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf4_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf4_6 n r c x y hh dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf4_5 n r c x y hh dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf4_4 n r c x y hg hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf4_3 n r c x y hh dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf4_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf4_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf4_0 n r c x y hj hg hne hh dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 1 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_18 (n r c x y : ℤ)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_17 (n r c x y : ℤ)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_16 (n r c x y : ℤ)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_15 (n r c x y : ℤ)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_14 (n r c x y : ℤ)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_13 (n r c x y : ℤ)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_12 (n r c x y : ℤ)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_11 (n r c x y : ℤ)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_10 (n r c x y : ℤ)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_9 (n r c x y : ℤ)
    (m8 : (horizontal n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_8 (n r c x y : ℤ)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_7 (n r c x y : ℤ)
    (m6 : (vertical n x y = true ∧ before 2 x y 1 r c = true))
    : False := by
  simp only [before, vertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_6 (n r c x y : ℤ)
    (hi : onI n r c)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, before, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_5 (n r c x y : ℤ)
    (hi : onI n r c)
    (dist : touch (some (r, c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [onI, touch, before, bottomLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_4 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (dist : touch (some (r, c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [touch, before, bottomRight, bottomCorner, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_3 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [before, penultimateEdge, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_2 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_1 (n r c x y : ℤ)
    (hg : bottomCorner n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c - 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 1 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomCorner, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf5_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomCorner n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, c)) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 1 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomCorner, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem bottomCornerPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomCorner n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, c)) (position n 1 r c x y)) : lexI (x,y) ((r - 1), (c - 2)) := by
  by_contra hh
  have hd : dead n 1 r c x y = false := by
    cases h : dead n 1 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, c)) (some (landing n 1 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf5_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 1 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf5_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf5_18 n r c x y m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf5_17 n r c x y m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf5_16 n r c x y m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf5_15 n r c x y m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf5_14 n r c x y m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf5_13 n r c x y m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf5_12 n r c x y m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf5_11 n r c x y m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf5_10 n r c x y m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf5_9 n r c x y m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf5_8 n r c x y m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 1 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf5_7 n r c x y m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf5_6 n r c x y hi m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf5_5 n r c x y hi dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf5_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf5_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf5_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 1 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf5_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf5_0 n r c x y hj hg hne dist (priorityAlive0 n 1 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_6 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_5 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_4 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_3 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_2 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_1 (n r c x y : ℤ)
    (hg : vertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 1), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, downRight, vertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf6_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : vertical n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    (hh : ¬ lexI (x,y) ((r + 1), c))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, bottomLeft, vertical, abs_le, decide_eq_true_eq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = c ∨ y = (c + 1) ∨ y = (c + 2) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals omega

set_option maxRecDepth 6000 in
theorem verticalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : vertical n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r + 1), c) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf6_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf6_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf6_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf6_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf6_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf6_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf6_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf6_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf6_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf6_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf6_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf6_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf6_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf6_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf6_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf6_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf6_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf6_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf6_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf6_1 n r c x y hg hh dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf6_0 n r c x y hj hg dist m0 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive4 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_17 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_13 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_6 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomCorner, bottomVertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_5 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, bottomLeft, bottomVertical, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_4 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_3 (n r c x y : ℤ)
    (hg : bottomVertical n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, bottomVertical, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf7_0 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomVerticalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomVertical n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r + 2), (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf7_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf7_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf7_18 n r c x y hh dist
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf7_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf7_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf7_15 n r c x y hh dist
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf7_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf7_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf7_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf7_11 n r c x y hh dist
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf7_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf7_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf7_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf7_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf7_6 n r c x y hg hh dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf7_5 n r c x y hg hh dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf7_4 n r c x y hh dist
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf7_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf7_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf7_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf7_0 n r c x y hh dist

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_6 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_5 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_4 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_3 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_2 (n r c x y : ℤ)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontal n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, vertical, horizontal, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf8_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontal n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, horizontal, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem horizontalPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : horizontal n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 1)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf8_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf8_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf8_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf8_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf8_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf8_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf8_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf8_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf8_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf8_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf8_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf8_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf8_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf8_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf8_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf8_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf8_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf8_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf8_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf8_1 n r c x y hj hg hh dist (priorityAlive0 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf8_0 n r c x y hj hg dist m0 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_6 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_5 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_4 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_3 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_2 (n r c x y : ℤ)
    (hg : horizontalEnd n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, rightEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontalEnd n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, vertical, horizontalEnd, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf9_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : horizontalEnd n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m1 : ¬ (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    (m2 : ¬ (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, penultimateEdge, horizontalEnd, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem horizontalEndPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : horizontalEnd n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf9_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf9_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf9_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf9_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf9_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf9_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf9_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf9_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf9_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf9_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf9_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf9_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf9_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf9_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf9_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf9_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf9_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf9_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf9_2 n r c x y hg hh dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf9_1 n r c x y hj hg hh dist (priorityAlive0 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf9_0 n r c x y hj hg dist m0 m1 m2 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_18 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_17 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_16 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_15 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_14 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_13 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_10 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, horizontalEnd, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_9 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 3)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_8 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_7 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_6 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y - 1))))
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomCorner, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_5 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_4 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_3 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_2 (n r c x y : ℤ)
    (hg : oddReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, oddReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (d8 : ¬ (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, horizontal, oddReturn, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf10_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddReturn n r c = true)
    (dist : touch (some ((r + 1), c)) (some (x, y)))
    (m1 : ¬ (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, rightEdge, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem oddReturnPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : oddReturn n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), c)) (position n 2 r c x y)) : lexI (x,y) (r, (c - 3)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), c)) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf10_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf10_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf10_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf10_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf10_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf10_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf10_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf10_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf10_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf10_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf10_10 n r c x y hg m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf10_9 n r c x y hg hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf10_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf10_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf10_6 n r c x y hg dist m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf10_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf10_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf10_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf10_2 n r c x y hg hne dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf10_1 n r c x y hj hg dist m0 (priorityAlive1 n 2 r c x y hd) (priorityAlive8 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf10_0 n r c x y hj hg dist m1 (priorityAlive0 n 2 r c x y hd) (priorityAlive1 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_18 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_17 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_16 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_15 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_14 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_13 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_10 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, horizontalEnd, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_9 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_8 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomVertical, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_7 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (dist : touch (some ((r + 1), c)) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_6 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : oddFinish n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    (d7 : ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) 2 r c = true))
    : False := by
  simp only [inBoard, before, bottomCorner, bottomVertical, oddFinish, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_5 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d7 : ¬ (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, bottomLeft, bottomVertical, oddFinish, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_4 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, bottomRight, bottomLeft, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_3 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, penultimateEdge, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_2 (n r c x y : ℤ)
    (hg : oddFinish n r c = true)
    (hne : (x,y) ≠ (r,c))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, oddFinish, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), c)) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (d3 : ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y 2 r c = true))
    (d5 : ¬ (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, rightEdge, bottomRight, bottomCorner, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf11_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : oddFinish n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), c)) (some (x, y)))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (m5 : ¬ (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d1 : ¬ (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) 2 r c = true))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, rightEdge, bottomLeft, bottomCorner, oddFinish, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = (c - 1) ∨ y = c ∨ y = (c + 1) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem oddFinishPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : oddFinish n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), c)) (position n 2 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), c)) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf11_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf11_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf11_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf11_17 n r c x y hg m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf11_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf11_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf11_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf11_13 n r c x y hg m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf11_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf11_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf11_10 n r c x y hg m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf11_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf11_8 n r c x y hg hh m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf11_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf11_6 n r c x y hn hg m5 (priorityAlive7 n 2 r c x y hd)
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf11_5 n r c x y hj hg m4 (priorityAlive7 n 2 r c x y hd)
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf11_4 n r c x y hj hg m3 (priorityAlive4 n 2 r c x y hd)
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf11_3 n r c x y hg m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf11_2 n r c x y hg hne hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf11_1 n r c x y hj hg hh dist m0 (priorityAlive1 n 2 r c x y hd) (priorityAlive3 n 2 r c x y hd) (priorityAlive5 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf11_0 n r c x y hj hg hne dist m4 m5 (priorityAlive0 n 2 r c x y hd) (priorityAlive1 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_18 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_16 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_15 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_14 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateUp, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_13 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_12 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_11 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_10 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_9 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_8 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_7 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (hh : ¬ lexI (x,y) ((r - 2), c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, vertical, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_6 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_5 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_4 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_3 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_2 (n r c x y : ℤ)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateUp n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, vertical, penultimateUp, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf12_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateUp n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, bottomLeft, penultimateUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateUpPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateUp n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 2), c) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf12_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf12_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf12_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf12_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf12_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf12_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf12_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf12_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf12_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf12_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf12_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf12_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf12_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf12_7 n r c x y hg hh dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf12_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf12_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf12_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf12_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf12_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf12_1 n r c x y hj hg hne dist m0 (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf12_0 n r c x y hj hg dist m0 m3 m4 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_18 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_16 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_6 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_5 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_4 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_3 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_2 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, penultimateRight, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_1 (n r c x y : ℤ)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf13_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateRight n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 3)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, bottomRight, bottomLeft, penultimateRight, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateRightPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateRight n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 3)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf13_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf13_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf13_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf13_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf13_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf13_15 n r c x y hh m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf13_14 n r c x y hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf13_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf13_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf13_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf13_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf13_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf13_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf13_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf13_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf13_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf13_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf13_3 n r c x y hg hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf13_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf13_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf13_0 n r c x y hj hg hh m3 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_18 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_16 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), y)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_14 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateRight, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_13 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y - 1))))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddFinish, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y - 1))))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, oddReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_10 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_9 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_8 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_7 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, vertical, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_6 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_5 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_4 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateReturn, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_3 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : penultimateReturn n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 2 r c = true))
    : False := by
  simp only [inBoard, before, penultimateEdge, penultimateRight, penultimateReturn, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_2 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, penultimateReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_1 (n r c x y : ℤ)
    (hg : penultimateReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, downRight, penultimateReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf14_0 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hj : onI n x y)
    (hg : penultimateReturn n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some ((r + 1), (c + 1))) (some (x, y)))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 2 r c = true))
    (hh : ¬ lexI (x,y) (r, (c - 2)))
    : False := by
  simp only [lexI,onI, touch, inBoard, before, downRight, penultimateEdge, penultimateRight, penultimateReturn, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  have ex : x = r ∨ x = (r + 1) ∨ x = (r + 2) := by omega
  have ey : y = c ∨ y = (c + 1) ∨ y = (c + 2) := by omega
  rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;> subst x <;> subst y
  all_goals first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxRecDepth 6000 in
theorem penultimateReturnPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateReturn n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf14_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf14_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf14_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf14_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf14_16 n r c x y hg m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf14_15 n r c x y hh dist m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf14_14 n r c x y hg hh m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf14_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf14_12 n r c x y hh dist m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf14_11 n r c x y hh dist m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf14_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf14_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf14_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf14_7 n r c x y hg dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf14_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf14_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf14_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf14_3 n r c x y hn hg m2 (priorityAlive13 n 2 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf14_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf14_1 n r c x y hg hne dist m0
  rw [if_neg m0] at dist
  exact priorityLeaf14_0 n r c x y hn hj hg hne dist (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd) (priorityAlive13 n 2 r c x y hd) hh

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_17 (n r c x y : ℤ)
    (dist : touch (some ((r + 1), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_15 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_14 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_13 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddFinish, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, oddReturn, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontalEnd, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, before, horizontal, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (dist : touch (some ((r + 1), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_6 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_5 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_4 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (dist : touch (some ((r + 1), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_3 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, penultimateEdge, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_2 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, rightEdge, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_1 (n r c x y : ℤ)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf15_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : penultimateLeft n r c = true)
    (hh : ¬ lexI (x,y) (r, (c + 1)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, bottomRight, bottomLeft, penultimateLeft, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem penultimateLeftPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : penultimateLeft n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 1), (c + 1))) (position n 2 r c x y)) : lexI (x,y) (r, (c + 1)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 1), (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf15_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf15_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf15_18 n r c x y hh m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf15_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf15_16 n r c x y hh m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf15_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf15_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf15_13 n r c x y hh m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf15_12 n r c x y hh m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf15_11 n r c x y hh m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf15_10 n r c x y hh m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf15_9 n r c x y hh m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf15_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf15_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf15_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf15_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf15_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf15_3 n r c x y hg hh m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf15_2 n r c x y hg hh m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf15_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf15_0 n r c x y hj hg hh m3 m4 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_18 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomUp, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_17 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_16 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_15 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateReturn, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_14 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    (d14 : ¬ (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, penultimateRight, penultimateReturn, bottomUp, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_13 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_12 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_11 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_10 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_9 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_8 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m7 : (bottomVertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomVertical, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_7 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (hh : ¬ lexI (x,y) ((r - 3), (c - 2)))
    (dist : touch (some (r, (c - 1))) (some ((x + 2), (y + 1))))
    (m6 : (vertical n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, vertical, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_6 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, bottomUp, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_5 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, (c - 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, bottomUp, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_4 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d4 : ¬ (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, bottomRight, bottomLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_3 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y - 1))))
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateEdge, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_2 (n r c x y : ℤ)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_1 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some ((x + 1), (y + 1))))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (d3 : ¬ (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y 2 r c = true))
    (d6 : ¬ (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, vertical, bottomUp, abs_le, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf16_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomUp n r c = true)
    (dist : touch (some (r, (c - 1))) (some (x, y)))
    (m0 : ¬ (downRight n x y = true ∧ before 1 x y 2 r c = true))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    : False := by
  simp only [onI, touch, inBoard, before, downRight, bottomRight, bottomLeft, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomUpPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomUp n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, (c - 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 3), (c - 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, (c - 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf16_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf16_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf16_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf16_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf16_16 n r c x y hg dist m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf16_15 n r c x y hg dist m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf16_14 n r c x y hj hg m13 (priorityAlive14 n 2 r c x y hd)
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf16_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf16_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf16_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf16_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf16_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf16_8 n r c x y hg m7
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf16_7 n r c x y hg hh dist m6
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf16_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf16_5 n r c x y hg hne dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf16_4 n r c x y hj hg dist m3 (priorityAlive4 n 2 r c x y hd)
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf16_3 n r c x y hg dist m2
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf16_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf16_1 n r c x y hj hg dist m0 (priorityAlive3 n 2 r c x y hd) (priorityAlive6 n 2 r c x y hd)
  rw [if_neg m0] at dist
  exact priorityLeaf16_0 n r c x y hj hg dist m0 m3 m4 (priorityAlive0 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_20 (n r c x y : ℤ)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_19 (n r c x y : ℤ)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 2 r c = true))
    : False := by
  simp only [before, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_18 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_17 (n r c x y : ℤ)
    (dist : touch (some (r, (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomUp, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 1), y)))
    (m15 : (penultimateLeft n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [lexI, touch, before, penultimateLeft, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_15 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_14 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, penultimateRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_13 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_12 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m11 : (oddFinish n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddFinish, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_11 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [before, oddReturn, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_10 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), (y + 2))))
    (m9 : (horizontalEnd n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontalEnd, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_9 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), (y + 2))))
    (m8 : (horizontal n x y = true ∧ before 2 x y 2 r c = true))
    : False := by
  simp only [touch, before, horizontal, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_6 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [before, bottomCorner, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_5 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_4 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (hne : (x,y) ≠ (r,c))
    (dist : touch (some (r, (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, bottomRight, bottomAdvance, abs_le, decide_eq_true_eq, Prod.mk.injEq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_3 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomAdvance n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 2 r c = true))
    (d15 : ¬ (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) 2 r c = true))
    : False := by
  simp only [onI, inBoard, before, penultimateEdge, penultimateLeft, bottomAdvance, decide_eq_true_eq] at *
  first | omega | (simp only [not_and_or, not_or, not_not] at *; omega) | grind

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_2 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (dist : touch (some (r, (c + 1))) (some ((x + 1), y)))
    (m1 : (rightEdge n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [touch, before, rightEdge, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_1 (n r c x y : ℤ)
    (hg : bottomAdvance n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (m0 : (downRight n x y = true ∧ before 1 x y 2 r c = true))
    : False := by
  simp only [lexI, before, downRight, bottomAdvance, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf17_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : bottomAdvance n r c = true)
    (hh : ¬ lexI (x,y) ((r - 1), (c + 2)))
    (dist : touch (some (r, (c + 1))) (some (x, y)))
    (m3 : ¬ (bottomRight n x y = true ∧ before 1 x y 2 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 2 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 2 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, penultimateEdge, bottomRight, bottomAdvance, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem bottomAdvancePriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : bottomAdvance n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some (r, (c + 1))) (position n 2 r c x y)) : lexI (x,y) ((r - 1), (c + 2)) := by
  by_contra hh
  have hd : dead n 2 r c x y = false := by
    cases h : dead n 2 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some (r, (c + 1))) (some (landing n 2 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf17_20 n r c x y m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 2 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf17_19 n r c x y m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf17_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf17_17 n r c x y dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf17_16 n r c x y hh dist m15
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf17_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf17_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf17_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf17_12 n r c x y hg m11
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf17_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf17_10 n r c x y hg dist m9
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf17_9 n r c x y hg dist m8
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf17_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 2 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf17_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf17_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf17_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf17_4 n r c x y hg hne dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf17_3 n r c x y hj hg m2 (priorityAlive15 n 2 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf17_2 n r c x y hg dist m1
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 2 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf17_1 n r c x y hg hh m0
  rw [if_neg m0] at dist
  exact priorityLeaf17_0 n r c x y hj hg hh dist m3 (priorityAlive0 n 2 r c x y hd) (priorityAlive2 n 2 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_20 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m19 : (evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true))
    : False := by
  simp only [before, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_19 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 3), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_18 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_17 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomUp, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_15 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m14 : (penultimateReturn n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, penultimateReturn, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_14 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m13 : (penultimateRight n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, penultimateRight, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_13 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_11 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_6 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [before, bottomCorner, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_5 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, evenFinishFour, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_4 (n r c x y : ℤ)
    (hg : evenFinishFour n r c = true)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [lexI, before, bottomRight, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_3 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf18_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : evenFinishFour n r c = true)
    (hh : ¬ lexI (x,y) ((r + 3), c))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 3 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 3 r c = true))
    : False := by
  simp only [onI, lexI, inBoard, before, downRight, penultimateEdge, evenFinishFour, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem evenFinishFourPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : evenFinishFour n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 2), (c + 1))) (position n 3 r c x y)) : lexI (x,y) ((r + 3), c) := by
  by_contra hh
  have hd : dead n 3 r c x y = false := by
    cases h : dead n 3 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 2), (c + 1))) (some (landing n 3 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf18_20 n r c x y hg m19
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf18_19 n r c x y hh dist
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf18_18 n r c x y hh dist
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf18_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf18_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf18_15 n r c x y hg m14
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf18_14 n r c x y hg m13
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf18_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf18_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf18_11 n r c x y hh dist
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf18_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf18_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf18_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf18_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf18_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf18_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf18_4 n r c x y hg hh m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf18_3 n r c x y hh dist
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf18_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf18_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf18_0 n r c x y hj hg hh (priorityAlive0 n 3 r c x y hd) (priorityAlive2 n 3 r c x y hd)

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_20 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 3), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_19 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m18 : (evenFinishFour n x y = true ∧ before 3 x y 3 r c = true))
    : False := by
  simp only [before, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_18 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m17 : (bottomAdvance n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, bottomAdvance, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_17 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some ((x - 1), (y - 1))))
    (m16 : (bottomUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomUp, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_16 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_15 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_14 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_13 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m12 : (penultimateUp n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [touch, before, penultimateUp, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_12 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y - 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_11 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m10 : (oddReturn n x y = true ∧ before 2 x y 3 r c = true))
    : False := by
  simp only [before, oddReturn, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_10 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_9 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 2))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_8 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_7 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 2), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_6 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (m5 : (bottomCorner n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [before, bottomCorner, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_5 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y - 1))))
    (m4 : (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomLeft, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_4 (n r c x y : ℤ)
    (hg : evenFinishTwo n r c = true)
    (dist : touch (some ((r + 2), (c + 1))) (some (x, (y + 1))))
    (m3 : (bottomRight n x y = true ∧ before 1 x y 3 r c = true))
    : False := by
  simp only [touch, before, bottomRight, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_3 (n r c x y : ℤ)
    (hn : 5 ≤ n)
    (hg : evenFinishTwo n r c = true)
    (m2 : (penultimateEdge n x y = true ∧ before 1 x y 3 r c = true))
    (d13 : ¬ (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) 3 r c = true))
    : False := by
  simp only [inBoard, before, penultimateEdge, penultimateRight, evenFinishTwo, decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_2 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), y)))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_1 (n r c x y : ℤ)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some ((x + 1), (y + 1))))
    : False := by
  simp only [lexI, touch, abs_le] at *
  omega

set_option maxHeartbeats 1500000 in
theorem priorityLeaf19_0 (n r c x y : ℤ)
    (hj : onI n x y)
    (hg : evenFinishTwo n r c = true)
    (hh : ¬ lexI (x,y) ((r + 2), (c + 2)))
    (dist : touch (some ((r + 2), (c + 1))) (some (x, y)))
    (m4 : ¬ (bottomLeft n x y = true ∧ before 1 x y 3 r c = true))
    (d0 : ¬ (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) 3 r c = true))
    (d2 : ¬ (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) 3 r c = true))
    : False := by
  simp only [onI, lexI, touch, inBoard, before, downRight, penultimateEdge, bottomLeft, evenFinishTwo, abs_le, decide_eq_true_eq] at *
  omega

set_option maxRecDepth 6000 in
theorem evenFinishTwoPriority (n r c x y : ℤ) (hn : 5 ≤ n) (hi : onI n r c) (hj : onI n x y)
    (hg : evenFinishTwo n r c = true) (hne : (x,y) ≠ (r,c))
    (near : touch (some ((r + 2), (c + 1))) (position n 3 r c x y)) : lexI (x,y) ((r + 2), (c + 2)) := by
  by_contra hh
  have hd : dead n 3 r c x y = false := by
    cases h : dead n 3 r c x y <;> simp_all only [position, touch, Bool.false_eq_true, if_false, if_true]
  have dist : touch (some ((r + 2), (c + 1))) (some (landing n 3 r c x y)) := by
    simpa only [position,hd,Bool.false_eq_true,if_false] using near
  unfold landing at dist
  by_cases m19 : evenFinishTwo n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m19] at dist
    exact priorityLeaf19_20 n r c x y hh dist
  rw [if_neg m19] at dist
  by_cases m18 : evenFinishFour n x y = true ∧ before 3 x y 3 r c = true
  · rw [if_pos m18] at dist
    exact priorityLeaf19_19 n r c x y hg m18
  rw [if_neg m18] at dist
  by_cases m17 : bottomAdvance n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m17] at dist
    exact priorityLeaf19_18 n r c x y hg m17
  rw [if_neg m17] at dist
  by_cases m16 : bottomUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m16] at dist
    exact priorityLeaf19_17 n r c x y hg dist m16
  rw [if_neg m16] at dist
  by_cases m15 : penultimateLeft n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m15] at dist
    exact priorityLeaf19_16 n r c x y hh dist
  rw [if_neg m15] at dist
  by_cases m14 : penultimateReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m14] at dist
    exact priorityLeaf19_15 n r c x y hh dist
  rw [if_neg m14] at dist
  by_cases m13 : penultimateRight n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m13] at dist
    exact priorityLeaf19_14 n r c x y hh dist
  rw [if_neg m13] at dist
  by_cases m12 : penultimateUp n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m12] at dist
    exact priorityLeaf19_13 n r c x y hg dist m12
  rw [if_neg m12] at dist
  by_cases m11 : oddFinish n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m11] at dist
    exact priorityLeaf19_12 n r c x y hh dist
  rw [if_neg m11] at dist
  by_cases m10 : oddReturn n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m10] at dist
    exact priorityLeaf19_11 n r c x y hg m10
  rw [if_neg m10] at dist
  by_cases m9 : horizontalEnd n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m9] at dist
    exact priorityLeaf19_10 n r c x y hh dist
  rw [if_neg m9] at dist
  by_cases m8 : horizontal n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m8] at dist
    exact priorityLeaf19_9 n r c x y hh dist
  rw [if_neg m8] at dist
  by_cases m7 : bottomVertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m7] at dist
    exact priorityLeaf19_8 n r c x y hh dist
  rw [if_neg m7] at dist
  by_cases m6 : vertical n x y = true ∧ before 2 x y 3 r c = true
  · rw [if_pos m6] at dist
    exact priorityLeaf19_7 n r c x y hh dist
  rw [if_neg m6] at dist
  by_cases m5 : bottomCorner n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m5] at dist
    exact priorityLeaf19_6 n r c x y hg m5
  rw [if_neg m5] at dist
  by_cases m4 : bottomLeft n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m4] at dist
    exact priorityLeaf19_5 n r c x y hg dist m4
  rw [if_neg m4] at dist
  by_cases m3 : bottomRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m3] at dist
    exact priorityLeaf19_4 n r c x y hg dist m3
  rw [if_neg m3] at dist
  by_cases m2 : penultimateEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m2] at dist
    exact priorityLeaf19_3 n r c x y hn hg m2 (priorityAlive13 n 3 r c x y hd)
  rw [if_neg m2] at dist
  by_cases m1 : rightEdge n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m1] at dist
    exact priorityLeaf19_2 n r c x y hh dist
  rw [if_neg m1] at dist
  by_cases m0 : downRight n x y = true ∧ before 1 x y 3 r c = true
  · rw [if_pos m0] at dist
    exact priorityLeaf19_1 n r c x y hh dist
  rw [if_neg m0] at dist
  exact priorityLeaf19_0 n r c x y hj hg hh dist m4 (priorityAlive0 n 3 r c x y hd) (priorityAlive2 n 3 r c x y hd)

end OMA.Kings.Trace
