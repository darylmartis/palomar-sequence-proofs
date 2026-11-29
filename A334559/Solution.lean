module

public import KingsProof.Transitions
public import KingsProof.Captures
public import KingsProof.Priority
public import KingsProof.Endgame
public import KingsProof.Connection
public import KingsProof.Small

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

theorem passThird {n r c x y : ℤ} (hn : 5 ≤ n) (hrc : onI n r c) (hxy : onI n x y)
    (hp : capture n 3 r c = none) : ¬ adjacent n 3 r c x y := by
  have ho : onI n (n-3) (n-3) := by unfold onI; omega
  have sum1 : n-3+1 = n-2 := by omega
  have sum2 : n-3+2 = n-1 := by omega
  have sum3 : n-3+3 = n := by omega
  apply passThirdCore hn hrc hxy hp
  · intro he
    by_cases h4 : n % 4 = 0
    · have g : evenFinishFour n (n-3) (n-3) = true := by simp [evenFinishFour, h4, sum3]
      simpa only [sum1,sum2] using evenFinishFourActor hn ho g
    · have g : evenFinishTwo n (n-3) (n-3) = true := by
        simp only [evenFinishTwo,decide_eq_true_eq]; omega
      simpa only [sum1,sum2] using evenFinishTwoActor hn ho g
  · intro he
    by_cases h4 : n % 4 = 0
    · have g : evenFinishFour n (n-3) (n-3) = true := by simp [evenFinishFour, h4, sum3]
      simpa only [victim3,h4,if_true,sum2,sum3] using evenFinishFourVictim hn ho g
    · have g : evenFinishTwo n (n-3) (n-3) = true := by
        simp only [evenFinishTwo,decide_eq_true_eq]; omega
      simpa only [victim3,if_neg h4,sum2,sum3] using evenFinishTwoVictim hn ho g

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def EventOK (n s r c : ℤ) (e : Capture) : Prop :=
  onI n e.victim.1 e.victim.2 ∧ e.victim ≠ (r,c) ∧
  position n s r c r c = some e.source ∧ position n s r c e.victim.1 e.victim.2 = some e.dest ∧
  touch (some e.source) (some e.dest) ∧ ∀ x y, onI n x y → adjacent n s r c x y → lexI (x,y) e.victim

theorem makeEventOK {n s r c : ℤ} {e : Capture}
    (ha : position n s r c r c = some e.source)
    (hv : position n s r c e.victim.1 e.victim.2 = some e.dest)
    (hm : ∀ x y, onI n x y → (x,y) ≠ (r,c) → touch (some e.source) (position n s r c x y) → lexI (x,y) e.victim)
    (hon : onI n e.victim.1 e.victim.2) (hne : e.victim ≠ (r,c))
    (ht : touch (some e.source) (some e.dest)) : EventOK n s r c e := by
  refine ⟨hon,hne,ha,hv,ht,?_⟩
  rintro x y hj ⟨hxy,hq⟩
  rw [ha] at hq
  exact hm x y hj hxy hq

set_option maxHeartbeats 1200000 in
theorem eventsOK {n s r c : ℤ} {e : Capture} (hn : 5 ≤ n) (hi : onI n r c)
    (hp : capture n s r c = some e) : EventOK n s r c e := by
  unfold capture at hp
  by_cases h0 : s = 1 ∧ downRight n r c = true
  · rw [if_pos h0] at hp
    have g0 := h0.2
    have hs := h0.1
    subst s
    cases hp
    refine makeEventOK (downRightActor hn hi g0) (downRightVictim hn hi g0)
      (fun x y hj he ht => downRightPriority n r c x y hn hi hj g0 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [downRight,decide_eq_true_eq,onI] at ho g0
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h0] at hp
  by_cases h1 : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos h1] at hp
    have g1 := h1.2
    have hs := h1.1
    subst s
    cases hp
    refine makeEventOK (rightEdgeActor hn hi g1) (rightEdgeVictim hn hi g1)
      (fun x y hj he ht => rightEdgePriority n r c x y hn hi hj g1 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [rightEdge,decide_eq_true_eq,onI] at ho g1
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h1] at hp
  by_cases h2 : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos h2] at hp
    have g2 := h2.2
    have hs := h2.1
    subst s
    cases hp
    refine makeEventOK (penultimateEdgeActor hn hi g2) (penultimateEdgeVictim hn hi g2)
      (fun x y hj he ht => penultimateEdgePriority n r c x y hn hi hj g2 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateEdge,decide_eq_true_eq,onI] at ho g2
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h2] at hp
  by_cases h3 : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos h3] at hp
    have g3 := h3.2
    have hs := h3.1
    subst s
    cases hp
    refine makeEventOK (bottomRightActor hn hi g3) (bottomRightVictim hn hi g3)
      (fun x y hj he ht => bottomRightPriority n r c x y hn hi hj g3 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomRight,decide_eq_true_eq,onI] at ho g3
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h3] at hp
  by_cases h4 : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos h4] at hp
    have g4 := h4.2
    have hs := h4.1
    subst s
    cases hp
    refine makeEventOK (bottomLeftActor hn hi g4) (bottomLeftVictim hn hi g4)
      (fun x y hj he ht => bottomLeftPriority n r c x y hn hi hj g4 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomLeft,decide_eq_true_eq,onI] at ho g4
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h4] at hp
  by_cases h5 : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos h5] at hp
    have g5 := h5.2
    have hs := h5.1
    subst s
    cases hp
    refine makeEventOK (bottomCornerActor hn hi g5) (bottomCornerVictim hn hi g5)
      (fun x y hj he ht => bottomCornerPriority n r c x y hn hi hj g5 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomCorner,decide_eq_true_eq,onI] at ho g5
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h5] at hp
  by_cases h6 : s = 2 ∧ vertical n r c = true
  · rw [if_pos h6] at hp
    have g6 := h6.2
    have hs := h6.1
    subst s
    cases hp
    refine makeEventOK (verticalActor hn hi g6) (verticalVictim hn hi g6)
      (fun x y hj he ht => verticalPriority n r c x y hn hi hj g6 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [vertical,decide_eq_true_eq,onI] at ho g6
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h6] at hp
  by_cases h7 : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos h7] at hp
    have g7 := h7.2
    have hs := h7.1
    subst s
    cases hp
    refine makeEventOK (bottomVerticalActor hn hi g7) (bottomVerticalVictim hn hi g7)
      (fun x y hj he ht => bottomVerticalPriority n r c x y hn hi hj g7 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomVertical,decide_eq_true_eq,onI] at ho g7
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h7] at hp
  by_cases h8 : s = 2 ∧ horizontal n r c = true
  · rw [if_pos h8] at hp
    have g8 := h8.2
    have hs := h8.1
    subst s
    cases hp
    refine makeEventOK (horizontalActor hn hi g8) (horizontalVictim hn hi g8)
      (fun x y hj he ht => horizontalPriority n r c x y hn hi hj g8 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [horizontal,decide_eq_true_eq,onI] at ho g8
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h8] at hp
  by_cases h9 : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos h9] at hp
    have g9 := h9.2
    have hs := h9.1
    subst s
    cases hp
    refine makeEventOK (horizontalEndActor hn hi g9) (horizontalEndVictim hn hi g9)
      (fun x y hj he ht => horizontalEndPriority n r c x y hn hi hj g9 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [horizontalEnd,decide_eq_true_eq,onI] at ho g9
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h9] at hp
  by_cases h10 : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos h10] at hp
    have g10 := h10.2
    have hs := h10.1
    subst s
    cases hp
    refine makeEventOK (oddReturnActor hn hi g10) (oddReturnVictim hn hi g10)
      (fun x y hj he ht => oddReturnPriority n r c x y hn hi hj g10 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [oddReturn,decide_eq_true_eq,onI] at ho g10
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h10] at hp
  by_cases h11 : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos h11] at hp
    have g11 := h11.2
    have hs := h11.1
    subst s
    cases hp
    refine makeEventOK (oddFinishActor hn hi g11) (oddFinishVictim hn hi g11)
      (fun x y hj he ht => oddFinishPriority n r c x y hn hi hj g11 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [oddFinish,decide_eq_true_eq,onI] at ho g11
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h11] at hp
  by_cases h12 : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos h12] at hp
    have g12 := h12.2
    have hs := h12.1
    subst s
    cases hp
    refine makeEventOK (penultimateUpActor hn hi g12) (penultimateUpVictim hn hi g12)
      (fun x y hj he ht => penultimateUpPriority n r c x y hn hi hj g12 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateUp,decide_eq_true_eq,onI] at ho g12
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h12] at hp
  by_cases h13 : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos h13] at hp
    have g13 := h13.2
    have hs := h13.1
    subst s
    cases hp
    refine makeEventOK (penultimateRightActor hn hi g13) (penultimateRightVictim hn hi g13)
      (fun x y hj he ht => penultimateRightPriority n r c x y hn hi hj g13 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateRight,decide_eq_true_eq,onI] at ho g13
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h13] at hp
  by_cases h14 : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos h14] at hp
    have g14 := h14.2
    have hs := h14.1
    subst s
    cases hp
    refine makeEventOK (penultimateReturnActor hn hi g14) (penultimateReturnVictim hn hi g14)
      (fun x y hj he ht => penultimateReturnPriority n r c x y hn hi hj g14 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateReturn,decide_eq_true_eq,onI] at ho g14
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h14] at hp
  by_cases h15 : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos h15] at hp
    have g15 := h15.2
    have hs := h15.1
    subst s
    cases hp
    refine makeEventOK (penultimateLeftActor hn hi g15) (penultimateLeftVictim hn hi g15)
      (fun x y hj he ht => penultimateLeftPriority n r c x y hn hi hj g15 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [penultimateLeft,decide_eq_true_eq,onI] at ho g15
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h15] at hp
  by_cases h16 : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos h16] at hp
    have g16 := h16.2
    have hs := h16.1
    subst s
    cases hp
    refine makeEventOK (bottomUpActor hn hi g16) (bottomUpVictim hn hi g16)
      (fun x y hj he ht => bottomUpPriority n r c x y hn hi hj g16 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomUp,decide_eq_true_eq,onI] at ho g16
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h16] at hp
  by_cases h17 : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos h17] at hp
    have g17 := h17.2
    have hs := h17.1
    subst s
    cases hp
    refine makeEventOK (bottomAdvanceActor hn hi g17) (bottomAdvanceVictim hn hi g17)
      (fun x y hj he ht => bottomAdvancePriority n r c x y hn hi hj g17 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [bottomAdvance,decide_eq_true_eq,onI] at ho g17
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h17] at hp
  by_cases h18 : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos h18] at hp
    have g18 := h18.2
    have hs := h18.1
    subst s
    cases hp
    refine makeEventOK (evenFinishFourActor hn hi g18) (evenFinishFourVictim hn hi g18)
      (fun x y hj he ht => evenFinishFourPriority n r c x y hn hi hj g18 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [evenFinishFour,decide_eq_true_eq,onI] at ho g18
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h18] at hp
  by_cases h19 : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos h19] at hp
    have g19 := h19.2
    have hs := h19.1
    subst s
    cases hp
    refine makeEventOK (evenFinishTwoActor hn hi g19) (evenFinishTwoVictim hn hi g19)
      (fun x y hj he ht => evenFinishTwoPriority n r c x y hn hi hj g19 he ht) ?_ ?_ ?_
    · have ho := hi
      simp only [evenFinishTwo,decide_eq_true_eq,onI] at ho g19
      dsimp [onI]
      omega
    · intro he
      obtain ⟨hr,hc⟩ := Prod.mk.inj he
      try dsimp at hr hc
      omega
    · dsimp [touch]
      rw [abs_le,abs_le]
      omega
  rw [if_neg h19] at hp
  contradiction

theorem verifiedMove : MoveClaim := by
  intro n s r c x y hn hs ht hi hj
  have hu := update_general (s:=s) (r:=r) (c:=c) (x:=x) (y:=y) hn (by simpa [inBoard,onI] using hi) (by simpa [inBoard,onI] using hj)
    (fun e hp => by rw [(eventsOK hn hi hp).2.2.1]; rfl)
  cases hp : capture n s r c with
  | none =>
    refine ⟨?_,by simpa only [hp] using hu⟩
    have hz : s=1 ∨ s=2 ∨ s=3 := by omega
    rcases hz with h1|h2|h3
    · subst s
      simp [adjacent,position,passDead1 hn hi hp,touch]
    · subst s
      simp [adjacent,position,passDead2 hn hi hp,touch]
    · subst s
      exact passThird hn hi hj hp
  | some e =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := eventsOK hn hi hp
    exact ⟨h1,h2,h3,h4,h5,h6 x y hj,by simpa only [hp] using hu⟩

end OMA.Kings.Trace

namespace OMA.Kings.Trace

theorem pos_before_congr {n s i j t a b x y : ℤ} (hon : inBoard n x y = true)
    (h : ∀ z r c, inBoard n r c = true →
      before z r c s i j = before z r c t a b) :
    position n s i j x y = position n t a b x y := by
  have hg (z r c : ℤ) (v : Bool) :
      (inBoard n r c && v && before z r c s i j) =
        (inBoard n r c && v && before z r c t a b) := by
    cases hv : inBoard n r c with
    | false => rfl
    | true => rw [h _ _ _ hv]
  have hd : dead n s i j x y = dead n t a b x y := by
    unfold dead
    simp only [hg]
  have hl : landing n s i j x y = landing n t a b x y := by
    unfold landing
    simp only [h _ _ _ hon]
  simp only [position, hd, hl]

theorem boundaryRow : RowClaim := by
  intro n s r x y hn hs ht hr hnr hxy
  apply pos_before_congr (by simpa only [inBoard, onI, decide_eq_true_eq] using hxy)
  intro z u v huv
  simp only [inBoard, decide_eq_true_eq] at huv
  unfold before
  congr 1
  apply propext
  omega

theorem boundarySweep : SweepClaim := by
  intro n s x y hn hs ht hxy
  apply pos_before_congr (by simpa only [inBoard, onI, decide_eq_true_eq] using hxy)
  intro z u v huv
  simp only [inBoard, decide_eq_true_eq] at huv
  unfold before
  congr 1
  apply propext
  omega

theorem boundaryInit : InitClaim := by
  intro n x y hn hxy
  have hb (s u v : ℤ) (hs : 1 ≤ s) (huv : inBoard n u v = true) :
      before s u v 1 1 1 = false := by
    simp only [inBoard, decide_eq_true_eq] at huv
    simp only [before, decide_eq_false_iff_not]
    omega
  have hg (s u v : ℤ) (b : Bool) (hs : 1 ≤ s) :
      (inBoard n u v && b && before s u v 1 1 1) = false := by
    cases hv : inBoard n u v with
    | false => rfl
    | true => simp only [hb _ _ _ hs hv, Bool.and_false]
  have hhere : inBoard n x y = true := by
    simpa only [inBoard, onI, decide_eq_true_eq] using hxy
  have hd : dead n 1 1 1 x y = false := by
    simp only [dead, hg 1 _ _ _ (by decide), hg 2 _ _ _ (by decide),
      hg 3 _ _ _ (by decide), Bool.false_or]
  have hl : landing n 1 1 1 x y = (x,y) := by
    simp [landing, hb 1 _ _ (by decide) hhere, hb 2 _ _ (by decide) hhere,
      hb 3 _ _ (by decide) hhere]
  simp only [position, hd, Bool.false_eq_true, ↓reduceIte, hl]

end OMA.Kings.Trace

open OMA.Kings.Trace

theorem OMA.solution : OMA.S_oeis_a334559.PalomarTarget := by
  intro n hn
  by_cases h4 : n ≤ 4
  · exact OMA.Kings.Small.smallCases n hn h4
  · exact OMA.Kings.general_from_claims boundaryInit boundaryRow boundarySweep verifiedMove
      boundarySeparated boundaryWinner (by omega)

namespace OMA.S_oeis_a334559

/-- The winner of the elimination game agrees with the OEIS formula for every positive board size. -/
theorem main : PalomarTarget := OMA.solution

end OMA.S_oeis_a334559
