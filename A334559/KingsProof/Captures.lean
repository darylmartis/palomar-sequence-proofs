module

public import KingsProof.Trace

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

theorem dead_cases (n s r c x y : ℤ) : dead n s r c x y = true ↔
    (inBoard n (x - 1) (y - 1) = true ∧ downRight n (x - 1) (y - 1) = true ∧ before 1 (x - 1) (y - 1) s r c = true) ∨
    (inBoard n x (y + 1) = true ∧ rightEdge n x (y + 1) = true ∧ before 1 x (y + 1) s r c = true) ∨
    (inBoard n (x - 1) (y + 1) = true ∧ penultimateEdge n (x - 1) (y + 1) = true ∧ before 1 (x - 1) (y + 1) s r c = true) ∨
    (inBoard n (x + 1) y = true ∧ bottomRight n (x + 1) y = true ∧ before 1 (x + 1) y s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ bottomLeft n x (y + 2) = true ∧ before 1 x (y + 2) s r c = true) ∨
    (inBoard n (x + 1) (y + 2) = true ∧ bottomCorner n (x + 1) (y + 2) = true ∧ before 1 (x + 1) (y + 2) s r c = true) ∨
    (inBoard n (x - 1) y = true ∧ vertical n (x - 1) y = true ∧ before 2 (x - 1) y s r c = true) ∨
    (inBoard n (x - 2) (y - 2) = true ∧ bottomVertical n (x - 2) (y - 2) = true ∧ before 2 (x - 2) (y - 2) s r c = true) ∨
    (inBoard n x (y - 1) = true ∧ horizontal n x (y - 1) = true ∧ before 2 x (y - 1) s r c = true) ∨
    (inBoard n x (y - 2) = true ∧ horizontalEnd n x (y - 2) = true ∧ before 2 x (y - 2) s r c = true) ∨
    (inBoard n x (y + 3) = true ∧ oddReturn n x (y + 3) = true ∧ before 2 x (y + 3) s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ oddFinish n x (y + 2) = true ∧ before 2 x (y + 2) s r c = true) ∨
    (inBoard n (x + 2) y = true ∧ penultimateUp n (x + 2) y = true ∧ before 2 (x + 2) y s r c = true) ∨
    (inBoard n x (y - 3) = true ∧ penultimateRight n x (y - 3) = true ∧ before 2 x (y - 3) s r c = true) ∨
    (inBoard n x (y + 2) = true ∧ penultimateReturn n x (y + 2) = true ∧ before 2 x (y + 2) s r c = true) ∨
    (inBoard n x (y - 1) = true ∧ penultimateLeft n x (y - 1) = true ∧ before 2 x (y - 1) s r c = true) ∨
    (inBoard n (x + 3) (y + 2) = true ∧ bottomUp n (x + 3) (y + 2) = true ∧ before 2 (x + 3) (y + 2) s r c = true) ∨
    (inBoard n (x + 1) (y - 2) = true ∧ bottomAdvance n (x + 1) (y - 2) = true ∧ before 2 (x + 1) (y - 2) s r c = true) ∨
    (inBoard n (x - 3) y = true ∧ evenFinishFour n (x - 3) y = true ∧ before 3 (x - 3) y s r c = true) ∨
    (inBoard n (x - 2) (y - 2) = true ∧ evenFinishTwo n (x - 2) (y - 2) = true ∧ before 3 (x - 2) (y - 2) s r c = true) := by
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true, or_assoc, and_assoc]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

set_option maxHeartbeats 2000000 in
theorem downRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : downRight n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [downRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem downRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (_hg : downRight n r c = true) :
    position n 1 r c (r + 1) (c + 1) = some ((r + 1), (c + 1)) := by
  simp only [downRight, decide_eq_true_eq] at _hg
  unfold onI at _ho
  have hd : dead n 1 r c (r + 1) (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  have b2 : before 2 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) (c + 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem rightEdgeActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : rightEdge n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [rightEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem rightEdgeVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : rightEdge n r c = true) :
    position n 1 r c r (c - 1) = some ((r + 1), c) := by
  simp only [rightEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r (c - 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 1) 1 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 r (c - 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c - 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c - 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c - 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c - 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r (c - 1) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r (c - 1) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateEdgeActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateEdge n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [penultimateEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem penultimateEdgeVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateEdge n r c = true) :
    position n 1 r c (r + 1) (c - 1) = some ((r + 1), (c - 1)) := by
  simp only [penultimateEdge, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r + 1) (c - 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  have b2 : before 2 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) (c - 1) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomRight n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomRight n r c = true) :
    position n 1 r c (r - 1) c = some (r, (c + 1)) := by
  simp only [bottomRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r - 1) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) c 1 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) c 1 r c = false := by
    simp [before]
  have b3 : before 3 (r - 1) c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r - 1) c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r - 1) c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r - 1) c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r - 1) c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r - 1) c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r - 1) c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomLeftActor {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : bottomLeft n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomLeft, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomLeftVictim {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : bottomLeft n r c = true) :
    position n 1 r c r (c - 2) = some (r, (c - 1)) := by
  simp only [bottomLeft, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 1 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 1 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 1 r c = false := by
    simp [before]
  have b3 : before 3 r (c - 2) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c - 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c - 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : bottomRight n r (c - 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_pos h3]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomCornerActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomCorner n r c = true) :
    position n 1 r c r c = some (r, c) := by
  simp only [bottomCorner, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 1 r c = false := by
    simp [before]
  have b2 : before 2 r c 1 r c = false := by
    simp [before]
  have b3 : before 3 r c 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true,and_false,↓reduceIte]

set_option maxHeartbeats 2000000 in
theorem bottomCornerVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomCorner n r c = true) :
    position n 1 r c (r - 1) (c - 2) = some (r, (c - 1)) := by
  simp only [bottomCorner, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 1 r c (r - 1) (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) (c - 2) 1 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) (c - 2) 1 r c = false := by
    simp [before]
  have b3 : before 3 (r - 1) (c - 2) 1 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r - 1) (c - 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r - 1) (c - 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r - 1) (c - 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r - 1) (c - 2) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r - 1) (c - 2) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r - 1) (c - 2) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem verticalActor {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : vertical n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [vertical, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem verticalVictim {n r c : ℤ} (_hn : 5 ≤ n) (ho : onI n r c) (hg : vertical n r c = true) :
    position n 2 r c (r + 1) c = some ((r + 2), (c + 1)) := by
  simp only [vertical, decide_eq_true_eq] at hg
  unfold onI at ho
  have hd : dead n 2 r c (r + 1) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 1) c 2 r c = true := by
    simp [before]
  have b2 : before 2 (r + 1) c 2 r c = false := by
    simp [before]
  have b3 : before 3 (r + 1) c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n (r + 1) c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n (r + 1) c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n (r + 1) c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n (r + 1) c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n (r + 1) c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n (r + 1) c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomVerticalActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomVertical n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [bottomVertical, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem bottomVerticalVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomVertical n r c = true) :
    position n 2 r c (r + 2) (c + 2) = some ((r + 2), (c + 1)) := by
  simp only [bottomVertical, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r + 2) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 2) (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r + 2) (c + 2) 2 r c = false := by
    simp [before]
  have b3 : before 3 (r + 2) (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  by_cases h5 : bottomCorner n (r + 2) (c + 2) = true
  · rw [if_pos h5] <;> (first | rfl | (apply Prod.ext <;> dsimp <;> omega))
  rw [if_neg h5]
  simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : bottomLeft n (r + 2) (c + 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_pos h4]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem horizontalActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontal n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [horizontal, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem horizontalVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontal n r c = true) :
    position n 2 r c r (c + 1) = some ((r + 1), (c + 2)) := by
  simp only [horizontal, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 1) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 1) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 1) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c + 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r (c + 1) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r (c + 1) = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem horizontalEndActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontalEnd n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [horizontalEnd, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem horizontalEndVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : horizontalEnd n r c = true) :
    position n 2 r c r (c + 2) = some ((r + 1), (c + 2)) := by
  simp only [horizontalEnd, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 2) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 2) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 2) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 2) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r (c + 2) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r (c + 2) = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddReturnActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddReturn n r c = true) :
    position n 2 r c r c = some ((r + 1), c) := by
  simp only [oddReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddReturnVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddReturn n r c = true) :
    position n 2 r c r (c - 3) = some ((r + 1), (c - 1)) := by
  simp only [oddReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 3) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 3) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 3) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 3) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 3) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 3) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 3) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 3) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r (c - 3) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r (c - 3) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r (c - 3) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r (c - 3) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r (c - 3) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : horizontal n r (c - 3) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_pos h8]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem oddFinishActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddFinish n r c = true) :
    position n 2 r c r c = some ((r + 1), c) := by
  simp only [oddFinish, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_pos h1]

set_option maxHeartbeats 2000000 in
theorem oddFinishVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : oddFinish n r c = true) :
    position n 2 r c r (c - 2) = some ((r + 2), (c - 1)) := by
  simp only [oddFinish, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r (c - 2) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r (c - 2) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r (c - 2) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r (c - 2) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r (c - 2) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : bottomVertical n r (c - 2) = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_pos h7]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateUpActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateUp n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateUpVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateUp n r c = true) :
    position n 2 r c (r - 2) c = some (r, (c + 1)) := by
  simp only [penultimateUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 2) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 2) c 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 2) c 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 2) c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 2) c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 2) c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r - 2) c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n (r - 2) c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n (r - 2) c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n (r - 2) c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n (r - 2) c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n (r - 2) c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n (r - 2) c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n (r - 2) c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n (r - 2) c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n (r - 2) c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateRightActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateRight n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateRightVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateRight n r c = true) :
    position n 2 r c r (c + 3) = some ((r + 1), (c + 2)) := by
  simp only [penultimateRight, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 3) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 3) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 3) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 3) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 3) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 3) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 3) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : penultimateEdge n r (c + 3) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_pos h2]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateReturnActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateReturn n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateReturnVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateReturn n r c = true) :
    position n 2 r c r (c - 2) = some ((r + 1), c) := by
  simp only [penultimateReturn, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 r (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : penultimateRight n r (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_pos h13]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem penultimateLeftActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateLeft n r c = true) :
    position n 2 r c r c = some ((r + 1), (c + 1)) := by
  simp only [penultimateLeft, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : ¬ penultimateEdge n r c = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_neg h2]
  all_goals simp only [penultimateEdge,decide_eq_true_eq] at h2
  have h1 : ¬ rightEdge n r c = true := by
    simp only [rightEdge,decide_eq_true_eq]
    omega
  rw [if_neg h1]
  all_goals simp only [rightEdge,decide_eq_true_eq] at h1
  have h0 : downRight n r c = true := by
    simp only [downRight,decide_eq_true_eq]
    omega
  rw [if_pos h0]

set_option maxHeartbeats 2000000 in
theorem penultimateLeftVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : penultimateLeft n r c = true) :
    position n 2 r c r (c + 1) = some ((r + 1), c) := by
  simp only [penultimateLeft, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r (c + 1) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r (c + 1) 2 r c = true := by
    simp [before]
  have b2 : before 2 r (c + 1) 2 r c = false := by
    simp [before]
  have b3 : before 3 r (c + 1) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r (c + 1) = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r (c + 1) = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : ¬ bottomRight n r (c + 1) = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_neg h3]
  all_goals simp only [bottomRight,decide_eq_true_eq] at h3
  have h2 : penultimateEdge n r (c + 1) = true := by
    simp only [penultimateEdge,decide_eq_true_eq]
    omega
  rw [if_pos h2]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomUpActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomUp n r c = true) :
    position n 2 r c r c = some (r, (c - 1)) := by
  simp only [bottomUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_pos h4]

set_option maxHeartbeats 2000000 in
theorem bottomUpVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomUp n r c = true) :
    position n 2 r c (r - 3) (c - 2) = some ((r - 1), (c - 1)) := by
  simp only [bottomUp, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 3) (c - 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 3) (c - 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 3) (c - 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 3) (c - 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 3) (c - 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 3) (c - 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r - 3) (c - 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n (r - 3) (c - 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n (r - 3) (c - 2) = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n (r - 3) (c - 2) = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n (r - 3) (c - 2) = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n (r - 3) (c - 2) = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n (r - 3) (c - 2) = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n (r - 3) (c - 2) = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n (r - 3) (c - 2) = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n (r - 3) (c - 2) = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem bottomAdvanceActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomAdvance n r c = true) :
    position n 2 r c r c = some (r, (c + 1)) := by
  simp only [bottomAdvance, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 2 r c = true := by
    simp [before]
  have b2 : before 2 r c 2 r c = false := by
    simp [before]
  have b3 : before 3 r c 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h5 : ¬ bottomCorner n r c = true := by
    simp only [bottomCorner,decide_eq_true_eq]
    omega
  rw [if_neg h5]
  all_goals simp only [bottomCorner,decide_eq_true_eq] at h5
  have h4 : ¬ bottomLeft n r c = true := by
    simp only [bottomLeft,decide_eq_true_eq]
    omega
  rw [if_neg h4]
  all_goals simp only [bottomLeft,decide_eq_true_eq] at h4
  have h3 : bottomRight n r c = true := by
    simp only [bottomRight,decide_eq_true_eq]
    omega
  rw [if_pos h3]

set_option maxHeartbeats 2000000 in
theorem bottomAdvanceVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : bottomAdvance n r c = true) :
    position n 2 r c (r - 1) (c + 2) = some (r, (c + 2)) := by
  simp only [bottomAdvance, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 2 r c (r - 1) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r - 1) (c + 2) 2 r c = true := by
    simp [before]
  have b2 : before 2 (r - 1) (c + 2) 2 r c = true := by
    simp [before]
  have b3 : before 3 (r - 1) (c + 2) 2 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r - 1) (c + 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r - 1) (c + 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : penultimateLeft n (r - 1) (c + 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_pos h15]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

set_option maxHeartbeats 2000000 in
theorem evenFinishFourActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishFour n r c = true) :
    position n 3 r c r c = some ((r + 2), (c + 1)) := by
  simp only [evenFinishFour, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 3 r c = true := by
    simp [before]
  have b2 : before 2 r c 3 r c = true := by
    simp [before]
  have b3 : before 3 r c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n r c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n r c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]

set_option maxHeartbeats 2000000 in
theorem evenFinishFourVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishFour n r c = true) :
    position n 3 r c (r + 3) c = some ((r + 3), (c + 2)) := by
  simp only [evenFinishFour, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c (r + 3) c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 3) c 3 r c = true := by
    simp [before]
  have b2 : before 2 (r + 3) c 3 r c = true := by
    simp [before]
  have b3 : before 3 (r + 3) c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : bottomAdvance n (r + 3) c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_pos h17]

set_option maxHeartbeats 2000000 in
theorem evenFinishTwoActor {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishTwo n r c = true) :
    position n 3 r c r c = some ((r + 2), (c + 1)) := by
  simp only [evenFinishTwo, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c r c = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 r c 3 r c = true := by
    simp [before]
  have b2 : before 2 r c 3 r c = true := by
    simp [before]
  have b3 : before 3 r c 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n r c = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n r c = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n r c = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : ¬ penultimateReturn n r c = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_neg h14]
  all_goals simp only [penultimateReturn,decide_eq_true_eq] at h14
  have h13 : ¬ penultimateRight n r c = true := by
    simp only [penultimateRight,decide_eq_true_eq]
    omega
  rw [if_neg h13]
  all_goals simp only [penultimateRight,decide_eq_true_eq] at h13
  have h12 : ¬ penultimateUp n r c = true := by
    simp only [penultimateUp,decide_eq_true_eq]
    omega
  rw [if_neg h12]
  all_goals simp only [penultimateUp,decide_eq_true_eq] at h12
  have h11 : ¬ oddFinish n r c = true := by
    simp only [oddFinish,decide_eq_true_eq]
    omega
  rw [if_neg h11]
  all_goals simp only [oddFinish,decide_eq_true_eq] at h11
  have h10 : ¬ oddReturn n r c = true := by
    simp only [oddReturn,decide_eq_true_eq]
    omega
  rw [if_neg h10]
  all_goals simp only [oddReturn,decide_eq_true_eq] at h10
  have h9 : ¬ horizontalEnd n r c = true := by
    simp only [horizontalEnd,decide_eq_true_eq]
    omega
  rw [if_neg h9]
  all_goals simp only [horizontalEnd,decide_eq_true_eq] at h9
  have h8 : ¬ horizontal n r c = true := by
    simp only [horizontal,decide_eq_true_eq]
    omega
  rw [if_neg h8]
  all_goals simp only [horizontal,decide_eq_true_eq] at h8
  have h7 : ¬ bottomVertical n r c = true := by
    simp only [bottomVertical,decide_eq_true_eq]
    omega
  rw [if_neg h7]
  all_goals simp only [bottomVertical,decide_eq_true_eq] at h7
  have h6 : vertical n r c = true := by
    simp only [vertical,decide_eq_true_eq]
    omega
  rw [if_pos h6]

set_option maxHeartbeats 2000000 in
theorem evenFinishTwoVictim {n r c : ℤ} (_hn : 5 ≤ n) (_ho : onI n r c) (hg : evenFinishTwo n r c = true) :
    position n 3 r c (r + 2) (c + 2) = some ((r + 3), (c + 2)) := by
  simp only [evenFinishTwo, decide_eq_true_eq] at hg
  unfold onI at _ho
  have hd : dead n 3 r c (r + 2) (c + 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [dead_cases] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [inBoard, before, downRight, rightEdge, penultimateEdge, bottomRight, bottomLeft, bottomCorner, vertical, bottomVertical, horizontal, horizontalEnd, oddReturn, oddFinish, penultimateUp, penultimateRight, penultimateReturn, penultimateLeft, bottomUp, bottomAdvance, evenFinishFour, evenFinishTwo, decide_eq_true_eq] at h
      omega
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have b1 : before 1 (r + 2) (c + 2) 3 r c = true := by
    simp [before]
  have b2 : before 2 (r + 2) (c + 2) 3 r c = true := by
    simp [before]
  have b3 : before 3 (r + 2) (c + 2) 3 r c = false := by
    simp [before]
  simp only [landing,b1,b2,b3,Bool.false_eq_true, and_true,and_false,↓reduceIte]
  have h17 : ¬ bottomAdvance n (r + 2) (c + 2) = true := by
    simp only [bottomAdvance,decide_eq_true_eq]
    omega
  rw [if_neg h17]
  all_goals simp only [bottomAdvance,decide_eq_true_eq] at h17
  have h16 : ¬ bottomUp n (r + 2) (c + 2) = true := by
    simp only [bottomUp,decide_eq_true_eq]
    omega
  rw [if_neg h16]
  all_goals simp only [bottomUp,decide_eq_true_eq] at h16
  have h15 : ¬ penultimateLeft n (r + 2) (c + 2) = true := by
    simp only [penultimateLeft,decide_eq_true_eq]
    omega
  rw [if_neg h15]
  all_goals simp only [penultimateLeft,decide_eq_true_eq] at h15
  have h14 : penultimateReturn n (r + 2) (c + 2) = true := by
    simp only [penultimateReturn,decide_eq_true_eq]
    omega
  rw [if_pos h14]
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> omega)

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem no_event_cases {n s r c : ℤ} (hp : capture n s r c = none) :
    ¬ (s = 1 ∧ downRight n r c = true) ∧
    ¬ (s = 1 ∧ rightEdge n r c = true) ∧
    ¬ (s = 1 ∧ penultimateEdge n r c = true) ∧
    ¬ (s = 1 ∧ bottomRight n r c = true) ∧
    ¬ (s = 1 ∧ bottomLeft n r c = true) ∧
    ¬ (s = 1 ∧ bottomCorner n r c = true) ∧
    ¬ (s = 2 ∧ vertical n r c = true) ∧
    ¬ (s = 2 ∧ bottomVertical n r c = true) ∧
    ¬ (s = 2 ∧ horizontal n r c = true) ∧
    ¬ (s = 2 ∧ horizontalEnd n r c = true) ∧
    ¬ (s = 2 ∧ oddReturn n r c = true) ∧
    ¬ (s = 2 ∧ oddFinish n r c = true) ∧
    ¬ (s = 2 ∧ penultimateUp n r c = true) ∧
    ¬ (s = 2 ∧ penultimateRight n r c = true) ∧
    ¬ (s = 2 ∧ penultimateReturn n r c = true) ∧
    ¬ (s = 2 ∧ penultimateLeft n r c = true) ∧
    ¬ (s = 2 ∧ bottomUp n r c = true) ∧
    ¬ (s = 2 ∧ bottomAdvance n r c = true) ∧
    ¬ (s = 3 ∧ evenFinishFour n r c = true) ∧
    ¬ (s = 3 ∧ evenFinishTwo n r c = true) := by
  unfold capture at hp
  by_cases h0 : s = 1 ∧ downRight n r c = true
  · rw [if_pos h0] at hp
    contradiction
  rw [if_neg h0] at hp
  by_cases h1 : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos h1] at hp
    contradiction
  rw [if_neg h1] at hp
  by_cases h2 : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos h2] at hp
    contradiction
  rw [if_neg h2] at hp
  by_cases h3 : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos h3] at hp
    contradiction
  rw [if_neg h3] at hp
  by_cases h4 : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos h4] at hp
    contradiction
  rw [if_neg h4] at hp
  by_cases h5 : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos h5] at hp
    contradiction
  rw [if_neg h5] at hp
  by_cases h6 : s = 2 ∧ vertical n r c = true
  · rw [if_pos h6] at hp
    contradiction
  rw [if_neg h6] at hp
  by_cases h7 : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos h7] at hp
    contradiction
  rw [if_neg h7] at hp
  by_cases h8 : s = 2 ∧ horizontal n r c = true
  · rw [if_pos h8] at hp
    contradiction
  rw [if_neg h8] at hp
  by_cases h9 : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos h9] at hp
    contradiction
  rw [if_neg h9] at hp
  by_cases h10 : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos h10] at hp
    contradiction
  rw [if_neg h10] at hp
  by_cases h11 : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos h11] at hp
    contradiction
  rw [if_neg h11] at hp
  by_cases h12 : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos h12] at hp
    contradiction
  rw [if_neg h12] at hp
  by_cases h13 : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos h13] at hp
    contradiction
  rw [if_neg h13] at hp
  by_cases h14 : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos h14] at hp
    contradiction
  rw [if_neg h14] at hp
  by_cases h15 : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos h15] at hp
    contradiction
  rw [if_neg h15] at hp
  by_cases h16 : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos h16] at hp
    contradiction
  rw [if_neg h16] at hp
  by_cases h17 : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos h17] at hp
    contradiction
  rw [if_neg h17] at hp
  by_cases h18 : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos h18] at hp
    contradiction
  rw [if_neg h18] at hp
  by_cases h19 : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos h19] at hp
    contradiction
  rw [if_neg h19] at hp
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

set_option maxHeartbeats 4000000 in
theorem passDead1 {n r c : ℤ} (hn : 5 ≤ n) (ho : onI n r c)
    (hp : capture n 1 r c = none) : dead n 1 r c r c = true := by
  by_contra hd
  rw [dead_cases] at hd
  simp only [not_or] at hd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩ := hd
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19⟩ := no_event_cases hp
  unfold onI at ho
  by_cases h0 : c%2 = 0
  · by_cases h1 : c ≤ r + (0)
    · apply d0
      simp [downRight, before, inBoard]
      omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c = n - 0
        · by_cases h4 : c ≤ r + (1)
          · apply m2
            simp [penultimateEdge]
            omega
          · apply m1
            simp [rightEdge]
            omega
        · apply m0
          simp [downRight]
          omega
  · by_cases h1 : c ≤ r + (0)
    · by_cases h2 : r = n - 0
      · by_cases h3 : c%4 = 1
        · by_cases h4 : c ≤ r + (-2)
          · apply m3
            simp [bottomRight]
            omega
          · by_cases h5 : n%2 = 0
            · apply d2
              simp [penultimateEdge, before, inBoard]
              omega
            · apply m5
              simp [bottomCorner]
              omega
        · by_cases h4 : c = r + (-1)
          · apply d2
            simp [penultimateEdge, before, inBoard]
            omega
          · apply m4
            simp [bottomLeft]
            omega
      · apply m0
        simp [downRight]
        omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c = n - 0
        · apply m1
          simp [rightEdge]
          omega
        · apply m0
          simp [downRight]
          omega

set_option maxHeartbeats 4000000 in
theorem passDead2 {n r c : ℤ} (hn : 5 ≤ n) (ho : onI n r c)
    (hp : capture n 2 r c = none) : dead n 2 r c r c = true := by
  by_contra hd
  rw [dead_cases] at hd
  simp only [not_or] at hd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩ := hd
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19⟩ := no_event_cases hp
  unfold onI at ho
  by_cases h0 : c%2 = 0
  · by_cases h1 : c ≤ r + (0)
    · apply d0
      simp [downRight, before, inBoard]
      omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c ≤ n - 3
        · apply m8
          simp [horizontal]
          omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c = n - 0
            · by_cases h6 : c ≤ r + (1)
              · by_cases h7 : n%4 = 0
                · apply d15
                  simp [penultimateLeft, before, inBoard]
                  omega
                · apply d13
                  simp [penultimateRight, before, inBoard]
                  omega
              · apply d9
                simp [horizontalEnd, before, inBoard]
                omega
            · apply m9
              simp [horizontalEnd]
              omega
          · apply d1
            simp [rightEdge, before, inBoard]
            omega
  · by_cases h1 : c ≤ r + (0)
    · by_cases h2 : r%2 = 0
      · by_cases h3 : r ≤ n - 2
        · apply d6
          simp [vertical, before, inBoard]
          omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-4)
              · apply d4
                simp [bottomLeft, before, inBoard]
                omega
              · by_cases h7 : n%4 = 0
                · apply m17
                  simp [bottomAdvance]
                  omega
                · apply d2
                  simp [penultimateEdge, before, inBoard]
                  omega
            · by_cases h6 : c ≤ r + (-3)
              · apply m16
                simp [bottomUp]
                omega
              · apply d2
                simp [penultimateEdge, before, inBoard]
                omega
          · by_cases h5 : c%4 = 1
            · apply d3
              simp [bottomRight, before, inBoard]
              omega
            · by_cases h6 : c ≤ r + (-3)
              · apply d6
                simp [vertical, before, inBoard]
                omega
              · apply d5
                simp [bottomCorner, before, inBoard]
                omega
      · by_cases h3 : r ≤ n - 2
        · by_cases h4 : r = n - 2
          · by_cases h5 : c%4 = 1
            · apply m7
              simp [bottomVertical]
              omega
            · by_cases h6 : c ≤ r + (-2)
              · apply m6
                simp [vertical]
                omega
              · apply m7
                simp [bottomVertical]
                omega
          · apply m6
            simp [vertical]
            omega
        · by_cases h4 : n%2 = 0
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-2)
              · apply d3
                simp [bottomRight, before, inBoard]
                omega
              · apply m14
                simp [penultimateReturn]
                omega
            · by_cases h6 : c ≤ r + (-4)
              · apply m12
                simp [penultimateUp]
                omega
              · by_cases h7 : n%4 = 0
                · apply m15
                  simp [penultimateLeft]
                  omega
                · apply m13
                  simp [penultimateRight]
                  omega
          · by_cases h5 : c%4 = 1
            · by_cases h6 : c ≤ r + (-2)
              · apply d4
                simp [bottomLeft, before, inBoard]
                omega
              · apply d7
                simp [bottomVertical, before, inBoard]
                omega
            · apply d7
              simp [bottomVertical, before, inBoard]
              omega
    · by_cases h2 : r%2 = 0
      · apply d0
        simp [downRight, before, inBoard]
        omega
      · by_cases h3 : c ≤ n - 2
        · apply d8
          simp [horizontal, before, inBoard]
          omega
        · by_cases h4 : n%2 = 0
          · apply d1
            simp [rightEdge, before, inBoard]
            omega
          · by_cases h5 : c ≤ r + (2)
            · apply m11
              simp [oddFinish]
              omega
            · apply m10
              simp [oddReturn]
              omega

end OMA.Kings.Trace
