module

public import KingsProof.Trace

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings
open OMA.S_oeis_a334559

abbrev Cell := ℕ × ℕ
abbrev Square := ℤ × ℤ
abbrev Board := Cell → Option Square
def On (n : ℕ) (x : Cell) : Prop := x.1 < n ∧ x.2 < n
def LexLE (x y : Cell) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2
def tag (n : ℕ) (x : Cell) : ℕ := x.1*n + x.2 + 1
def decell (n j : ℕ) : Cell := ((j-1)/n, (j-1)%n)
def Adj (b : Board) (i j : Cell) : Prop :=
  j ≠ i ∧ ∃ p q, b i = some p ∧ b j = some q ∧ |q.1-p.1| ≤ 1 ∧ |q.2-p.2| ≤ 1
def Same (n : ℕ) (b c : Board) : Prop := ∀ j, On n j → c j = b j
def Legal (n : ℕ) (i : Cell) (b c : Board) : Prop :=
  ((∀ j, On n j → ¬ Adj b i j) ∧ Same n b c) ∨
  ∃ v, On n v ∧ Adj b i v ∧ (∀ j, On n j → Adj b i j → LexLE j v) ∧
    ∀ j, On n j → c j = if j = v then none else if j = i then b v else b j
def Matches (n : ℕ) (pos : ℕ → Option Square) (b : Board) : Prop :=
  ∀ j, On n j → pos (tag n j) = b j

theorem tag_bounds {n : ℕ} {x : Cell} (h : On n x) :
    1 ≤ tag n x ∧ tag n x ≤ n^2 := by
  obtain ⟨hr,hc⟩ := h
  have hw := Nat.mul_le_mul_right n (show x.1+1 ≤ n by omega)
  rw [Nat.add_mul] at hw
  simp only [one_mul] at hw
  dsimp [tag]
  rw [pow_two]
  omega

theorem decell_tag {n : ℕ} {x : Cell} (hx : On n x) : decell n (tag n x) = x := by
  obtain ⟨hr,hc⟩ := hx
  have hn : 0 < n := by omega
  apply Prod.ext
  · simp [decell, tag, Nat.mul_comm x.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc]
  · simp [decell, tag, Nat.add_mod, Nat.mod_eq_of_lt hc]

theorem tag_decell {n j : ℕ} (hj : 1 ≤ j) : tag n (decell n j) = j := by
  have h := Nat.mod_add_div (j-1) n
  dsimp [tag, decell]
  rw [Nat.mul_comm]
  omega

theorem on_decell {n j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n^2) : On n (decell n j) := by
  have hn : 0 < n := by by_contra! h; interval_cases n; simp_all
  exact ⟨(Nat.div_lt_iff_lt_mul hn).2 (by rw [← pow_two]; omega), Nat.mod_lt _ hn⟩

theorem tag_inj {n : ℕ} {x y : Cell} (hx : On n x) (hy : On n y) :
    tag n x = tag n y ↔ x = y := by
  constructor
  · intro h
    simpa only [decell_tag hx, decell_tag hy] using congrArg (decell n) h
  · rintro rfl
    rfl

theorem tag_le {n : ℕ} {x y : Cell} (hx : On n x) (h : LexLE x y) :
    tag n x ≤ tag n y := by
  obtain ⟨hr,hc⟩ := hx
  obtain h|⟨h,h'⟩ := h
  · have hw := Nat.mul_le_mul_right n (show x.1+1 ≤ y.1 by omega)
    rw [Nat.add_mul, one_mul] at hw
    dsimp [tag]
    omega
  · simp only [tag,h]
    omega

theorem near_iff {p : Square} {q : Option Square} :
    near p q = true ↔ ∃ z, q = some z ∧ |z.1-p.1| ≤ 1 ∧ |z.2-p.2| ≤ 1 := by
  cases q <;> simp [near]

theorem step_matches {n t : ℕ} {i : Cell} {b c : Board} {pos : ℕ → Option Square}
    (hi : On n i) (ht : t % n^2 + 1 = tag n i) (hm : Matches n pos b)
    (hl : Legal n i b c) : Matches n (step n pos t) c := by
  intro j hj
  unfold step
  rw [ht]
  cases hpi : pos (tag n i) with
  | none =>
    simp only
    rcases hl with ⟨_,hs⟩ | ⟨v,_,⟨_,p,q,hp,_⟩,_⟩
    · rw [hs j hj, hm j hj]
    · rw [←hm i hi,hpi] at hp
      contradiction
  | some p =>
    simp only
    let f := (Finset.Icc 1 (n^2)).filter (fun z => z ≠ tag n i ∧ near p (pos z) = true)
    have hmem (x : Cell) (hx : On n x) : tag n x ∈ f ↔ Adj b i x := by
      have hb := tag_bounds hx
      have hp : b i = some p := (hm i hi).symm.trans hpi
      simp [f, Finset.mem_Icc, hb.1, hb.2, tag_inj hx hi, hm x hx, Adj, hp, near_iff]
    have hextract {z : ℕ} (hz : z ∈ f) :
        On n (decell n z) ∧ tag n (decell n z) = z := by
      have hz' := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
      exact ⟨on_decell hz'.1 hz'.2,tag_decell hz'.1⟩
    change (if f.Nonempty then Function.update (Function.update pos (tag n i)
      (pos (f.sup id))) (f.sup id) none else pos) (tag n j) = c j
    rcases hl with ⟨hnone,hs⟩ | ⟨v,hv,hav,hmax,hu⟩
    · have hf : ¬ f.Nonempty := by
        rintro ⟨z,hz⟩
        obtain ⟨hx,he⟩ := hextract hz
        exact hnone _ hx ((hmem _ hx).1 (by rw [he]; exact hz))
      rw [if_neg hf,hs j hj,hm j hj]
    · have hv' := (hmem v hv).2 hav
      have hs : f.sup id = tag n v := by
        apply Nat.le_antisymm _ (Finset.le_sup (f := id) hv')
        apply Finset.sup_le
        intro z hz
        obtain ⟨hx,he⟩ := hextract hz
        have hz' : tag n (decell n z) ∈ f := by rw [he]; exact hz
        change z ≤ tag n v
        calc
          z = tag n (decell n z) := he.symm
          _ ≤ tag n v := tag_le hx (hmax _ hx ((hmem _ hx).1 hz'))
      rw [if_pos ⟨_,hv'⟩,hs,hu j hj]
      simp only [Function.update_apply,tag_inj hj hv,tag_inj hj hi,hm v hv,hm j hj]

theorem matches_same {n : ℕ} {p : ℕ → Option Square} {b c : Board}
    (h : Matches n p b) (he : Same n b c) : Matches n p c := by
  intro j hj
  exact (h j hj).trans (he j hj).symm

theorem certified (n rounds : ℕ) (P : ℕ → Cell → Board)
    (hinit : ∀ j, On n j → P 0 (0,0) j = some ((j.1 : ℤ),(j.2 : ℤ)))
    (hrow : ∀ s < rounds, ∀ r < n, Same n (P s (r,n)) (P s (r+1,0)))
    (hsweep : ∀ s < rounds, Same n (P s (n,0)) (P (s+1) (0,0)))
    (hlegal : ∀ s < rounds, ∀ i, On n i → Legal n i (P s i) (P s (i.1,i.2+1))) :
    Matches n (state n (rounds*n^2)) (P rounds (0,0)) := by
  have hstart : Matches n (state n 0) (P 0 (0,0)) := by
    intro j hj
    have hb := tag_bounds hj
    have hd := decell_tag hj
    rw [hinit j hj]
    simp only [state, init, hb.1, hb.2, and_self, if_true]
    congr 2
    · exact_mod_cast congrArg Prod.fst hd
    · exact_mod_cast congrArg Prod.snd hd
  have sweep (s : ℕ) (hs : s ≤ rounds) :
      Matches n (state n (s*n^2)) (P s (0,0)) := by
    induction s with
    | zero => simpa using hstart
    | succ s ih =>
      have hlt : s < rounds := by omega
      have row (r : ℕ) (hr : r ≤ n) :
          Matches n (state n (s*n^2+r*n)) (P s (r,0)) := by
        induction r with
        | zero => simpa using ih (by omega)
        | succ r ihr =>
          have hr' : r < n := by omega
          have col (c : ℕ) (hc : c ≤ n) :
              Matches n (state n (s*n^2+r*n+c)) (P s (r,c)) := by
            induction c with
            | zero => simpa using ihr (by omega)
            | succ c ihc =>
              have hi : On n (r,c) := ⟨hr',by omega⟩
              have hb := (tag_bounds hi).2
              change r*n+c+1 ≤ n^2 at hb
              have ht : (s*n^2+r*n+c) % n^2 + 1 = tag n (r,c) := by
                rw [Nat.add_assoc, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
                rfl
              exact step_matches hi ht (ihc (by omega)) (hlegal _ hlt _ hi)
          simpa only [Nat.succ_mul, Nat.add_assoc] using
            matches_same (col n (by omega)) (hrow s hlt r hr')
      simpa only [Nat.succ_mul, pow_two] using
        matches_same (row n (by omega)) (hsweep s hlt)
  exact sweep rounds (by omega)

theorem finished {n T : ℕ} {b : Board} {w : Cell} (hw : On n w)
    (hm : Matches n (state n T) b) (hnone : ∀ i, On n i → ∀ j, On n j → ¬ Adj b i j)
    (halive : (b w).isSome) (hmax : ∀ j, On n j → (b j).isSome → LexLE j w) :
    ∀ t ≥ T, maxAlive n (state n t) = tag n w := by
  have hn : 0 < n := by have := hw.1; omega
  have hpos : 0 < n^2 := by positivity
  have hsteady (t : ℕ) (ht : T ≤ t) : Matches n (state n t) b := by
    induction t,ht using Nat.le_induction with
    | base => exact hm
    | succ t ht ih =>
      let k := t % n^2 + 1
      have hlow : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
      have hupp : k ≤ n^2 := by dsimp [k]; have := Nat.mod_lt t hpos; omega
      have hi := on_decell hlow hupp
      exact step_matches hi (tag_decell hlow).symm ih
        (Or.inl ⟨hnone _ hi, fun _ _ => rfl⟩)
  intro t ht
  have hmatch := hsteady t ht
  unfold maxAlive
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hk,hak⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have hi := on_decell hk1 hk2
    have he := tag_decell (n:=n) hk1
    rw [← he,hmatch _ hi] at hak
    exact he ▸ tag_le hi (hmax _ hi hak)
  · apply Finset.le_sup (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr (tag_bounds hw), ?_⟩
    change (state n t (tag n w)).isSome = true
    rw [hmatch w hw]
    exact halive

end OMA.Kings

namespace OMA.Kings
open OMA.S_oeis_a334559
open Trace

def oneCell (i : Cell) : Point := ((i.1 : ℤ)+1,(i.2 : ℤ)+1)
def zeroCell (i : Point) : Cell := ((i.1-1).toNat,(i.2-1).toNat)
def lowerPoint (p : Point) : Square := (p.1-1,p.2-1)
def P (n s : ℕ) (k i : Cell) : Option Square :=
  (position n ((s : ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell i).1 (oneCell i).2).map lowerPoint

theorem on_oneCell {n : ℕ} {i : Cell} (hi : On n i) : onI n (oneCell i).1 (oneCell i).2 := by
  obtain ⟨a,b⟩ := hi
  dsimp [onI,oneCell]
  omega

theorem on_zeroCell {n : ℕ} {p : Point} (h : onI n p.1 p.2) : On n (zeroCell p) := by
  dsimp [onI] at h
  dsimp [On,zeroCell]
  omega

theorem one_zeroCell {n : ℤ} {p : Point} (h : onI n p.1 p.2) : oneCell (zeroCell p) = p := by
  dsimp [onI] at h
  apply Prod.ext <;> dsimp [oneCell,zeroCell] <;> omega

theorem oneCell_eq {i j : Cell} : oneCell i = oneCell j ↔ i = j := by
  simp [oneCell,Prod.ext_iff]

theorem lex_oneCell {i j : Cell} : lexI (oneCell i) (oneCell j) ↔ LexLE i j := by
  simp [lexI,oneCell,LexLE]

theorem touch_map (a b : Option Point) :
    (∃ p q, a.map lowerPoint = some p ∧ b.map lowerPoint = some q ∧
      |q.1-p.1| ≤ 1 ∧ |q.2-p.2| ≤ 1) ↔ touch a b := by
  cases a <;> cases b <;> simp [touch,lowerPoint]

theorem adj_P (n s : ℕ) (k i j : Cell) :
    Adj (P n s k) i j ↔ oneCell j ≠ oneCell i ∧
    touch (position n ((s:ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell i).1 (oneCell i).2)
      (position n ((s:ℤ)+1) (oneCell k).1 (oneCell k).2 (oneCell j).1 (oneCell j).2) := by
  simp only [Adj,P,touch_map]
  exact and_congr (not_congr oneCell_eq).symm Iff.rfl

theorem active_adj_P (n s : ℕ) (i j : Cell) :
    Adj (P n s i) i j ↔ adjacent n ((s:ℤ)+1) (oneCell i).1 (oneCell i).2
      (oneCell j).1 (oneCell j).2 := by
  exact adj_P n s i i j

theorem legal_P (move : MoveClaim) {n s : ℕ} (hn : 5 ≤ n) (hs : s < 3)
    (i : Cell) (hi : On n i) : Legal n i (P n s i) (P n s (i.1,i.2+1)) := by
  let k := oneCell i
  let t := (s:ℤ)+1
  have rule (j : Cell) (hj : On n j) :=
    move (n:ℤ) t k.1 k.2 (oneCell j).1 (oneCell j).2 (by exact_mod_cast hn)
      (by dsimp [t]; omega) (by dsimp [t]; omega) (on_oneCell hi) (on_oneCell hj)
  have after (j : Cell) : P n s (i.1,i.2+1) j =
      (position n t k.1 (k.2+1) (oneCell j).1 (oneCell j).2).map lowerPoint := by
    simp [P,k,t,oneCell,add_assoc]
  cases he : capture n t k.1 k.2 with
  | none =>
    left
    constructor
    · intro j hj
      have h := rule j hj
      rw [he] at h
      exact fun h' => h.1 ((active_adj_P n s i j).1 h')
    · intro j hj
      have h := rule j hj
      rw [he] at h
      exact (after j).trans (congrArg (Option.map lowerPoint) h.2)
  | some e =>
    have hr := rule i hi
    rw [he] at hr
    obtain ⟨hv,hd,ha,hp,ht,_⟩ := hr
    let v := zeroCell e.victim
    have hvi : On n v := on_zeroCell hv
    have hev : oneCell v = e.victim := one_zeroCell hv
    right
    refine ⟨v,hvi,?_,?_,?_⟩
    · apply (adj_P n s i i v).2
      rw [hev]
      refine ⟨hd,?_⟩
      change touch (position n t k.1 k.2 k.1 k.2) (position n t k.1 k.2 e.victim.1 e.victim.2)
      rw [ha,hp]
      exact ht
    · intro j hj hadj
      have h := rule j hj
      rw [he] at h
      apply lex_oneCell.mp
      rw [hev]
      exact h.2.2.2.2.2.1 ((active_adj_P n s i j).1 hadj)
    · intro j hj
      have h := rule j hj
      rw [he] at h
      have hg := congrArg (Option.map lowerPoint) h.2.2.2.2.2.2
      have hval : P n s i v = some (lowerPoint e.dest) := by
        unfold P
        rw [hev, hp]
        rfl
      rw [after]
      change (position n t k.1 (k.2+1) (oneCell j).1 (oneCell j).2).map lowerPoint =
        (if oneCell j = e.victim then none else if oneCell j = oneCell i then some e.dest
          else position n t k.1 k.2 (oneCell j).1 (oneCell j).2).map lowerPoint at hg
      have hviff : oneCell j = e.victim ↔ j = v := by
        rw [← hev]
        exact oneCell_eq
      change _ = (if j = v then none else if j = i then P n s i v else P n s i j)
      rw [hval]
      by_cases hjv : j = v
      · simpa only [if_pos hjv,if_pos (hviff.2 hjv),Option.map_none] using hg
      · have hDifferent := fun (h : oneCell j = e.victim) => hjv (hviff.1 h)
        by_cases hji : j = i
        · simpa only [if_neg hjv,if_neg hDifferent,if_pos hji,if_pos (oneCell_eq.2 hji),
            Option.map_some] using hg
        · have hnotI := fun (h : oneCell j = oneCell i) => hji (oneCell_eq.1 h)
          simpa only [if_neg hjv,if_neg hDifferent,if_neg hji,if_neg hnotI,P,k,t] using hg

theorem wOn {n : ℕ} (hn : 5 ≤ n) : onI n (W n).1 (W n).2 := by
  dsimp [W,onI]
  split_ifs <;> dsimp <;> omega

theorem wTag {n : ℕ} (hn : 5 ≤ n) : tag n (zeroCell (W n)) = a n := by
  by_cases ht : n = 5
  · subst n
    decide
  have hn6 : 6 ≤ n := by omega
  have h1 : n ≠ 1 := by omega
  have h4 : n ≠ 4 := by omega
  have hsub : 1 ≤ n := by omega
  have hodd : 1 ≤ (n-1)^2 := by nlinarith [Nat.sub_add_cancel hsub]
  have h3 : 3 ≤ n^2 := by nlinarith
  have h5 : 5 ≤ n^2 := by nlinarith
  dsimp [tag,zeroCell,W,a]
  rw [if_neg h1,if_neg h4]
  split_ifs <;> dsimp <;> try omega
  all_goals
    zify [hsub,hodd,h3,h5]
    simp only [Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-2-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-3-1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-5-1 by omega)]
    ring

theorem general_from_claims (initOK : InitClaim) (rowOK : RowClaim) (sweepOK : SweepClaim)
    (moveOK : MoveClaim) (sepOK : SeparatedClaim) (winOK : WinnerClaim)
    {n : ℕ} (hn : 5 ≤ n) : ∃ T : ℕ, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hs := certified n 3 (P n) (by
    intro j hj
    have h := initOK n (oneCell j).1 (oneCell j).2 hn' (on_oneCell hj)
    simpa [P,lowerPoint,oneCell] using congrArg (Option.map lowerPoint) h) (by
    intro s hs r hr j hj
    have h := rowOK n ((s:ℤ)+1) ((r:ℤ)+1) (oneCell j).1 (oneCell j).2 hn'
      (by omega) (by omega) (by omega) (by omega) (on_oneCell hj)
    simpa [P,oneCell,add_assoc] using congrArg (Option.map lowerPoint) h.symm) (by
    intro s hs j hj
    have h := sweepOK n ((s:ℤ)+1) (oneCell j).1 (oneCell j).2 hn' (by omega) (by omega)
      (on_oneCell hj)
    simpa [P,oneCell,add_assoc] using congrArg (Option.map lowerPoint) h.symm)
    (fun _ hs _ hi => legal_P moveOK hn hs _ hi)
  let w := zeroCell (W n)
  have hw : On n w := on_zeroCell (wOn hn)
  have he : oneCell w = W n := one_zeroCell (wOn hn)
  have halt (i : Cell) (hi : On n i) (j : Cell) (hj : On n j) : ¬ Adj (P n 3 (0,0)) i j := by
    intro ha
    have h := (adj_P n 3 (0,0) i j).1 ha
    exact sepOK n _ _ _ _ hn' (on_oneCell hi) (on_oneCell hj) h.1 h.2
  have hwin (j : Cell) (hj : On n j) := winOK n _ _ hn' (on_oneCell hj)
  have alive : ((P n 3 (0,0) w).isSome = true) := by
    change (Option.map lowerPoint (position n 4 1 1 (oneCell w).1 (oneCell w).2)).isSome = true
    simpa only [he,Option.isSome_map] using (hwin w hw).1
  have hmax (j : Cell) (hj : On n j) (ha : (P n 3 (0,0) j).isSome) : LexLE j w := by
    apply lex_oneCell.mp
    rw [he]
    apply (hwin j hj).2
    simpa [P,oneCell] using ha
  refine ⟨3*n^2,?_⟩
  rw [← wTag hn]
  exact finished hw hs halt alive hmax

end OMA.Kings
