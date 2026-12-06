import OMAStatements.S_oeis_a174386

/-!
An order-fifteen dissection of an 18-by-18 square.
Credit: @darylmartis (AI-assisted).
Each row records the right-angle vertex and the vector of the first leg.
The second leg is its counterclockwise quarter-turn.
-/

namespace Dissection174386

noncomputable section

open OMA.S_oeis_a174386

private structure Tile where
  x : ℤ
  y : ℤ
  u : ℤ
  w : ℤ

private def tiles : Fin 15 → Tile := ![
  ⟨18,18,-2,0⟩, ⟨18,16,-2,2⟩, ⟨18,9,0,7⟩, ⟨16,14,0,4⟩,
  ⟨12,14,4,4⟩, ⟨9,9,-9,-9⟩, ⟨11,14,0,-5⟩, ⟨11,14,1,0⟩,
  ⟨8,18,-3,-3⟩, ⟨0,18,0,-8⟩, ⟨0,10,0,-10⟩, ⟨18,9,-9,0⟩,
  ⟨10,10,-1,-1⟩, ⟨11,15,-6,0⟩, ⟨5,15,-5,-5⟩]

private def vertex (t : Tile) : Fin 3 → ℤ × ℤ :=
  ![(t.x,t.y), (t.x+t.u,t.y+t.w), (t.x-t.w,t.y+t.u)]
private def sq (t : Tile) : ℤ := t.u^2+t.w^2
private def origin (t : Tile) : ℝ × ℝ := (t.x,t.y)
private def vector (t : Tile) : ℂ := ⟨t.u,t.w⟩
private def loc (t : Tile) (a b : ℝ) : ℝ × ℝ :=
  (t.x + a*t.u-b*t.w,t.y+a*t.w+b*t.u)
private def length (t : Tile) : ℝ := ‖vector t‖
private noncomputable def angle (t : Tile) : ℝ := (vector t).arg

private theorem transform (t : Tile) (a b : ℝ) :
    triPoint (origin t) (length t) (angle t) a b = loc t a b := by
  let z := vector t
  have hc : ‖z‖ * Real.cos z.arg = (t.u : ℝ) := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = (t.w : ℝ) := Complex.norm_mul_sin_arg z
  change ((t.x : ℝ) + ‖z‖*(a*Real.cos z.arg-b*Real.sin z.arg),
          (t.y : ℝ) + ‖z‖*(a*Real.sin z.arg+b*Real.cos z.arg)) = _
  unfold loc
  rw [←hc,←hs]
  apply Prod.ext <;> dsimp <;> ring

private theorem len_sq (t : Tile) : (length t)^2 = (sq t : ℝ) := by
  rw [length, Complex.sq_norm]
  simp [Complex.normSq_apply,vector,sq,pow_two]

private def forms {K : Type*} [Ring K] (x y u w px py : K) : Fin 3 → K :=
  let a := u*(px-x)+w*(py-y)
  let b := -w*(px-x)+u*(py-y)
  fun k => if k = 0 then a else if k = 1 then b else u^2+w^2-a-b

private def f (t : Tile) (k : Fin 3) (p : ℝ × ℝ) : ℝ :=
  forms (t.x:ℝ) t.y t.u t.w p.1 p.2 k
private def fi (t : Tile) (k : Fin 3) (p : ℤ × ℤ) : ℤ :=
  forms t.x t.y t.u t.w p.1 p.2 k

private theorem affine (t s : Tile) (k : Fin 3) (a b : ℝ) :
    f t k (loc s a b) =
      (1-a-b)*(fi t k (vertex s 0):ℝ) + a*(fi t k (vertex s 1):ℝ) +
      b*(fi t k (vertex s 2):ℝ) := by
  fin_cases k <;> simp [f,fi,loc,forms,vertex] <;> ring

private theorem face_pos (t : Tile) (k : Fin 3) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : a+b<1) (ht : 0<sq t) :
    0<f t k (loc t a b) := by
  have h : 0 < (t.u:ℝ)^2+(t.w:ℝ)^2 := by exact_mod_cast ht
  have h' : 0 < 1-a-b := by linarith
  fin_cases k <;> simp [f,loc,forms]
  · nlinarith only [mul_pos ha h]
  · nlinarith only [mul_pos hb h]
  · nlinarith only [mul_pos h' h]

private theorem inside (t : Tile) (p : ℝ × ℝ) (ht : 0<sq t)
    (h0 : 0≤f t 0 p) (h1 : 0≤f t 1 p) (h2 : 0≤f t 2 p) :
    p ∈ isoRightTri (origin t) (length t) (angle t) := by
  let d : ℝ := (t.u:ℝ)^2+(t.w:ℝ)^2
  have hd : 0<d := by
    dsimp [d]
    exact_mod_cast ht
  refine ⟨f t 0 p/d,f t 1 p/d,div_nonneg h0 hd.le,div_nonneg h1 hd.le,?_,?_⟩
  · rw [←add_div,div_le_iff₀ hd,one_mul]
    dsimp [f,forms,d] at h2 ⊢
    linarith
  · rw [transform]
    apply Prod.ext <;> dsimp [f,forms,loc] <;> field_simp [ne_of_gt hd] <;> dsimp [d] <;> ring

private def separates (t s : Tile) : Prop :=
  ∃ k : Fin 3, ∀ j : Fin 3, fi t k (vertex s j) ≤ 0
private instance (t s : Tile) : Decidable (separates t s) := by
  unfold separates
  infer_instance

private theorem disj (t s : Tile) (ht : 0<sq t) (h : separates t s) :
    Disjoint (isoRightTriInterior (origin t) (length t) (angle t))
             (isoRightTriInterior (origin s) (length s) (angle s)) := by
  obtain ⟨k,hk⟩ := h
  rw [Set.disjoint_left]
  rintro p ⟨a,b,ha,hb,hab,hp⟩ ⟨c,e,hc,he,hce,hq⟩
  rw [transform] at hp hq
  have hpos:=face_pos t k a b ha hb hab ht
  rw [←hp,hq,affine] at hpos
  have h0 : (fi t k (vertex s 0):ℝ) ≤ 0 := by exact_mod_cast hk 0
  have h1 : (fi t k (vertex s 1):ℝ) ≤ 0 := by exact_mod_cast hk 1
  have h2 : (fi t k (vertex s 2):ℝ) ≤ 0 := by exact_mod_cast hk 2
  have hc' : 0 ≤ 1-c-e := by linarith
  linarith only [hpos,mul_nonpos_of_nonneg_of_nonpos hc' h0,
    mul_nonpos_of_nonneg_of_nonpos hc.le h1,mul_nonpos_of_nonneg_of_nonpos he.le h2]

private theorem positive : ∀ i, 0<sq (tiles i) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem separation : ∀ i j : Fin 15, i ≠ j →
    separates (tiles i) (tiles j) ∨ separates (tiles j) (tiles i) := by decide

private theorem valid (i : Fin 15) : ValidTileLeg (length (tiles i)) := by
  have cert : ∀ j : Fin 15, ∃ m : Fin 19, (0 : ℕ) < m.val ∧
      (sq (tiles j) = 2*(m.val:ℤ)^2 ∨ sq (tiles j) = (m.val:ℤ)^2) := by decide
  obtain ⟨m,hm,hmv⟩ := cert i
  have hs := len_sq (tiles i)
  have hp : (0:ℝ) < (sq (tiles i):ℝ) := by exact_mod_cast positive i
  refine ⟨?_,m.val,hm,?_⟩
  · have hn : 0≤length (tiles i) := norm_nonneg _
    nlinarith
  · rcases hmv with h|h
    · left
      have h' : (sq (tiles i):ℝ) = 2*(m.val:ℝ)^2 := by exact_mod_cast h
      linarith
    · right
      have h' : (sq (tiles i):ℝ) = (m.val:ℝ)^2 := by exact_mod_cast h
      linarith

private theorem distinct : Function.Injective (fun i => length (tiles i)) := by
  have cert : ∀ i j : Fin 15, sq (tiles i) = sq (tiles j) → i=j := by decide
  intro i j h
  change length (tiles i) = length (tiles j) at h
  apply cert
  have h' : (sq (tiles i):ℝ) = (sq (tiles j):ℝ) := by rw [←len_sq,←len_sq,h]
  exact_mod_cast h'

@[simp] private theorem at0 : tiles 0 = ⟨18,18,-2,0⟩ := rfl

@[simp] private theorem at1 : tiles 1 = ⟨18,16,-2,2⟩ := rfl

@[simp] private theorem at2 : tiles 2 = ⟨18,9,0,7⟩ := rfl

@[simp] private theorem at3 : tiles 3 = ⟨16,14,0,4⟩ := rfl

@[simp] private theorem at4 : tiles 4 = ⟨12,14,4,4⟩ := rfl

@[simp] private theorem at5 : tiles 5 = ⟨9,9,-9,-9⟩ := rfl

@[simp] private theorem at6 : tiles 6 = ⟨11,14,0,-5⟩ := rfl

@[simp] private theorem at7 : tiles 7 = ⟨11,14,1,0⟩ := rfl

@[simp] private theorem at8 : tiles 8 = ⟨8,18,-3,-3⟩ := rfl

@[simp] private theorem at9 : tiles 9 = ⟨0,18,0,-8⟩ := rfl

@[simp] private theorem at10 : tiles 10 = ⟨0,10,0,-10⟩ := rfl

@[simp] private theorem at11 : tiles 11 = ⟨18,9,-9,0⟩ := rfl

@[simp] private theorem at12 : tiles 12 = ⟨10,10,-1,-1⟩ := rfl

@[simp] private theorem at13 : tiles 13 = ⟨11,15,-6,0⟩ := rfl

@[simp] private theorem at14 : tiles 14 = ⟨5,15,-5,-5⟩ := rfl

private theorem tile0 (x y : ℝ) (h0 : 0 ≤ -x + 18) (h1 : 0 ≤ -y + 18) (h2 : 0 ≤ x + y - 34) :
    (x,y) ∈ isoRightTri (origin (tiles 0)) (length (tiles 0)) (angle (tiles 0)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 0) <;> rw [at0] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile1 (x y : ℝ) (h0 : 0 ≤ -x + y + 2) (h1 : 0 ≤ -x - y + 34) (h2 : 0 ≤ x - 16) :
    (x,y) ∈ isoRightTri (origin (tiles 1)) (length (tiles 1)) (angle (tiles 1)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 1) <;> rw [at1] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile2 (x y : ℝ) (h0 : 0 ≤ y - 9) (h1 : 0 ≤ -x + 18) (h2 : 0 ≤ x - y - 2) :
    (x,y) ∈ isoRightTri (origin (tiles 2)) (length (tiles 2)) (angle (tiles 2)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 2) <;> rw [at2] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile3 (x y : ℝ) (h0 : 0 ≤ y - 14) (h1 : 0 ≤ -x + 16) (h2 : 0 ≤ x - y + 2) :
    (x,y) ∈ isoRightTri (origin (tiles 3)) (length (tiles 3)) (angle (tiles 3)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 3) <;> rw [at3] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile4 (x y : ℝ) (h0 : 0 ≤ x + y - 26) (h1 : 0 ≤ -x + y - 2) (h2 : 0 ≤ -y + 18) :
    (x,y) ∈ isoRightTri (origin (tiles 4)) (length (tiles 4)) (angle (tiles 4)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 4) <;> rw [at4] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile5 (x y : ℝ) (h0 : 0 ≤ -x - y + 18) (h1 : 0 ≤ x - y) (h2 : 0 ≤ y) :
    (x,y) ∈ isoRightTri (origin (tiles 5)) (length (tiles 5)) (angle (tiles 5)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 5) <;> rw [at5] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile6 (x y : ℝ) (h0 : 0 ≤ -y + 14) (h1 : 0 ≤ x - 11) (h2 : 0 ≤ -x + y + 2) :
    (x,y) ∈ isoRightTri (origin (tiles 6)) (length (tiles 6)) (angle (tiles 6)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 6) <;> rw [at6] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile7 (x y : ℝ) (h0 : 0 ≤ x - 11) (h1 : 0 ≤ y - 14) (h2 : 0 ≤ -x - y + 26) :
    (x,y) ∈ isoRightTri (origin (tiles 7)) (length (tiles 7)) (angle (tiles 7)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 7) <;> rw [at7] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile8 (x y : ℝ) (h0 : 0 ≤ -x - y + 26) (h1 : 0 ≤ x - y + 10) (h2 : 0 ≤ y - 15) :
    (x,y) ∈ isoRightTri (origin (tiles 8)) (length (tiles 8)) (angle (tiles 8)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 8) <;> rw [at8] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile9 (x y : ℝ) (h0 : 0 ≤ -y + 18) (h1 : 0 ≤ x) (h2 : 0 ≤ -x + y - 10) :
    (x,y) ∈ isoRightTri (origin (tiles 9)) (length (tiles 9)) (angle (tiles 9)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 9) <;> rw [at9] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile10 (x y : ℝ) (h0 : 0 ≤ -y + 10) (h1 : 0 ≤ x) (h2 : 0 ≤ -x + y) :
    (x,y) ∈ isoRightTri (origin (tiles 10)) (length (tiles 10)) (angle (tiles 10)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 10) <;> rw [at10] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile11 (x y : ℝ) (h0 : 0 ≤ -x + 18) (h1 : 0 ≤ -y + 9) (h2 : 0 ≤ x + y - 18) :
    (x,y) ∈ isoRightTri (origin (tiles 11)) (length (tiles 11)) (angle (tiles 11)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 11) <;> rw [at11] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile12 (x y : ℝ) (h0 : 0 ≤ -x - y + 20) (h1 : 0 ≤ x - y) (h2 : 0 ≤ y - 9) :
    (x,y) ∈ isoRightTri (origin (tiles 12)) (length (tiles 12)) (angle (tiles 12)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 12) <;> rw [at12] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile13 (x y : ℝ) (h0 : 0 ≤ -x + 11) (h1 : 0 ≤ -y + 15) (h2 : 0 ≤ x + y - 20) :
    (x,y) ∈ isoRightTri (origin (tiles 13)) (length (tiles 13)) (angle (tiles 13)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 13) <;> rw [at13] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem tile14 (x y : ℝ) (h0 : 0 ≤ -x - y + 20) (h1 : 0 ≤ x - y + 10) (h2 : 0 ≤ y - 10) :
    (x,y) ∈ isoRightTri (origin (tiles 14)) (length (tiles 14)) (angle (tiles 14)) := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  apply inside _ _ (positive 14) <;> rw [at14] <;> norm_num [f,forms,h20,h21] <;> linarith

private theorem strip0 (x y : ℝ) (xl : 0 ≤ x) (xr : x ≤ 5)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ x
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 10
  · exact ⟨10,tile10 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ x + 10
  · exact ⟨14,tile14 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨9,tile9 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip1 (x y : ℝ) (xl : 5 ≤ x) (xr : x ≤ 8)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ x
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 10
  · exact ⟨10,tile10 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ -x + 20
  · exact ⟨14,tile14 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 15
  · exact ⟨13,tile13 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ x + 10
  · exact ⟨8,tile8 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨9,tile9 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip2 (x y : ℝ) (xl : 8 ≤ x) (xr : x ≤ 9)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ x
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 10
  · exact ⟨10,tile10 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ -x + 20
  · exact ⟨14,tile14 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 15
  · exact ⟨13,tile13 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ -x + 26
  · exact ⟨8,tile8 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨4,tile4 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip3 (x y : ℝ) (xl : 9 ≤ x) (xr : x ≤ 10)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ -x + 18
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 9
  · exact ⟨11,tile11 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ x
  · exact ⟨12,tile12 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 10
  · exact ⟨10,tile10 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ -x + 20
  · exact ⟨14,tile14 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h5 : y ≤ 15
  · exact ⟨13,tile13 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h6 : y ≤ -x + 26
  · exact ⟨8,tile8 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨4,tile4 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip4 (x y : ℝ) (xl : 10 ≤ x) (xr : x ≤ 11)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ -x + 18
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 9
  · exact ⟨11,tile11 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ -x + 20
  · exact ⟨12,tile12 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 15
  · exact ⟨13,tile13 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ -x + 26
  · exact ⟨8,tile8 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨4,tile4 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip5 (x y : ℝ) (xl : 11 ≤ x) (xr : x ≤ 12)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ -x + 18
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 9
  · exact ⟨11,tile11 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ x - 2
  · exact ⟨2,tile2 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 14
  · exact ⟨6,tile6 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ -x + 26
  · exact ⟨7,tile7 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨4,tile4 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip6 (x y : ℝ) (xl : 12 ≤ x) (xr : x ≤ 16)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ -x + 18
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 9
  · exact ⟨11,tile11 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ x - 2
  · exact ⟨2,tile2 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ 14
  · exact ⟨6,tile6 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h4 : y ≤ x + 2
  · exact ⟨3,tile3 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨4,tile4 x y (by linarith) (by linarith) (by linarith)⟩

private theorem strip7 (x y : ℝ) (xl : 16 ≤ x) (xr : x ≤ 18)
    (yb : 0 ≤ y) (yt : y ≤ 18) : ∃ i : Fin 15, (x,y) ∈ isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i)) := by
  by_cases h0 : y ≤ -x + 18
  · exact ⟨5,tile5 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h1 : y ≤ 9
  · exact ⟨11,tile11 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h2 : y ≤ x - 2
  · exact ⟨2,tile2 x y (by linarith) (by linarith) (by linarith)⟩
  by_cases h3 : y ≤ -x + 34
  · exact ⟨1,tile1 x y (by linarith) (by linarith) (by linarith)⟩
  exact ⟨0,tile0 x y (by linarith) (by linarith) (by linarith)⟩

private theorem cover :
    (⋃ i, isoRightTri (origin (tiles i)) (length (tiles i)) (angle (tiles i))) = areaSquare 324 := by
  have hs : Real.sqrt (324:ℝ) = 18 := by norm_num
  ext ⟨x,y⟩
  rw [Set.mem_iUnion]
  change _ ↔ ((0 ≤ x ∧ x ≤ Real.sqrt 324) ∧ (0 ≤ y ∧ y ≤ Real.sqrt 324))
  rw [hs]
  constructor
  · rintro ⟨i,a,b,ha,hb,hab,he⟩
    rw [transform] at he
    fin_cases i
    · change (x,y) = loc (tiles 0) a b at he
      rw [at0] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 1) a b at he
      rw [at1] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 2) a b at he
      rw [at2] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 3) a b at he
      rw [at3] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 4) a b at he
      rw [at4] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 5) a b at he
      rw [at5] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 6) a b at he
      rw [at6] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 7) a b at he
      rw [at7] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 8) a b at he
      rw [at8] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 9) a b at he
      rw [at9] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 10) a b at he
      rw [at10] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 11) a b at he
      rw [at11] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 12) a b at he
      rw [at12] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 13) a b at he
      rw [at13] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
    · change (x,y) = loc (tiles 14) a b at he
      rw [at14] at he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      norm_num [loc] at hx hy
      constructor <;> constructor <;> linarith
  · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
    by_cases h0 : x ≤ 5
    · exact strip0 x y (by linarith) h0 hy hy'
    by_cases h1 : x ≤ 8
    · exact strip1 x y (by linarith) h1 hy hy'
    by_cases h2 : x ≤ 9
    · exact strip2 x y (by linarith) h2 hy hy'
    by_cases h3 : x ≤ 10
    · exact strip3 x y (by linarith) h3 hy hy'
    by_cases h4 : x ≤ 11
    · exact strip4 x y (by linarith) h4 hy hy'
    by_cases h5 : x ≤ 12
    · exact strip5 x y (by linarith) h5 hy hy'
    by_cases h6 : x ≤ 16
    · exact strip6 x y (by linarith) h6 hy hy'
    exact strip7 x y (by linarith) hx' hy hy'

private theorem witness : IsPerfectIRTS 15 324 (fun i => origin (tiles i))
    (fun i => length (tiles i)) (fun i => angle (tiles i)) := by
  refine ⟨by decide, valid, distinct, cover, ?_⟩
  intro i j hij
  rcases separation i j hij with h|h
  · exact disj _ _ (positive i) h
  · exact (disj _ _ (positive j) h).symm

private theorem smaller : minArea 15 ≤ 324 := by
  exact csInf_le (OrderBot.bddBelow _) ⟨_,_,_,witness⟩

end
end Dissection174386

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a174386.main) := by
  intro h
  have h15 : OMA.S_oeis_a174386.minArea 15 = 441 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsmall := Dissection174386.smaller
  omega

