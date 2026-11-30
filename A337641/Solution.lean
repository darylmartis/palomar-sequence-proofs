module

public import Mathlib

@[expose] public section

/-!
# OEIS A337641

[Source](https://oeis.org/A337641). The diagram is defined in
[OEIS A331456](https://oeis.org/A331456).

Take the central unit square with lower left corner at the origin, with four arms of
`n` unit squares. Draw a segment between each pair of lattice vertices whenever it
stays inside the cross. The regions of interest are the components of the central open
square after those segments are removed. Each segment that meets the open square
cuts it across from boundary to boundary, since its endpoints are lattice vertices.
The number of sides of a region is the number of extreme points of its polygonal closure.
Blomberg conjectures that the maximum over all arm lengths and regions is seven.
-/

-- Statement adapted from retiredrats, open-math-agents PR 121214.
namespace OMA.S_oeis_a337641

abbrev Point := ℝ × ℝ

/-- The union of the horizontal and vertical rectangles forming the cross. -/
def cross (n : ℕ) : Set Point :=
  {p | (-(n : ℝ) ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
    (-(n : ℝ) ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1)}

def fromLattice (v : ℤ × ℤ) : Point := (v.1, v.2)

/-- The segments drawn between distinct lattice vertices of the cross. -/
def drawing (n : ℕ) : Set Point :=
  {p | ∃ u v : ℤ × ℤ, u ≠ v ∧
    segment ℝ (fromLattice u) (fromLattice v) ⊆ cross n ∧
    p ∈ segment ℝ (fromLattice u) (fromLattice v)}

def openRegions (n : ℕ) : Set Point :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} \ drawing n

noncomputable def sideCount (n : ℕ) (p : Point) : ℕ∞ :=
  ((closure (connectedComponentIn (openRegions n) p)).extremePoints ℝ).encard

end OMA.S_oeis_a337641

/-!
# The largest number of sides in a central region of the equal-armed cross

Conjecture by Blomberg, OEIS A337641. The cross is defined in A331456.
https://oeis.org/A337641
https://oeis.org/A331456

Formal statement proposed by GitHub user @retiredrats in open-math-agents PR 121214.
Lean proof development for @darylmartis using OpenAI Codex (gpt-6).
-/

section

open OMA.S_oeis_a337641
namespace CrossDrawing

theorem vertical (n : ℕ) (u v : ℤ)
    (hu : -(n:ℝ) ≤ u ∧ (u:ℝ) ≤ n+1) (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) :
    segment ℝ (fromLattice (0,u)) (fromLattice (1,v)) ⊆ drawing n := by
  intro p hp
  refine ⟨(0,u),(1,v),by simp,?_,hp⟩
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  right
  change -(n:ℝ) ≤ a*(u:ℝ)+b*(v:ℝ) ∧ a*(u:ℝ)+b*(v:ℝ) ≤ (n:ℝ)+1 ∧
    0 ≤ a*(0:ℤ)+b*(1:ℤ) ∧ a*(0:ℤ)+b*(1:ℤ) ≤ 1
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add]
  refine ⟨?_,?_,hb,by linarith⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu.1 ha, mul_le_mul_of_nonneg_left hv.1 hb,
      congrArg (fun t : ℝ => t * (n:ℝ)) hab]
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb,
      congrArg (fun t : ℝ => t * (n:ℝ)) hab]

theorem horizontal (n : ℕ) (u v : ℤ)
    (hu : -(n:ℝ) ≤ u ∧ (u:ℝ) ≤ n+1) (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) :
    segment ℝ (fromLattice (u,0)) (fromLattice (v,1)) ⊆ drawing n := by
  intro p hp
  refine ⟨(u,0),(v,1),by simp,?_,hp⟩
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  left
  change -(n:ℝ) ≤ a*(u:ℝ)+b*(v:ℝ) ∧ a*(u:ℝ)+b*(v:ℝ) ≤ (n:ℝ)+1 ∧
    0 ≤ a*(0:ℤ)+b*(1:ℤ) ∧ a*(0:ℤ)+b*(1:ℤ) ≤ 1
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add]
  refine ⟨?_,?_,hb,by linarith⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu.1 ha, mul_le_mul_of_nonneg_left hv.1 hb,
      congrArg (fun t : ℝ => t * (n:ℝ)) hab]
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb,
      congrArg (fun t : ℝ => t * (n:ℝ)) hab]

theorem avoidVertical {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (u v : ℤ) (hu : -(n:ℝ) ≤ u ∧ (u:ℝ) ≤ n+1)
    (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) :
    p.2 ≠ (1-p.1)*u+p.1*v := by
  intro h
  apply hp.2
  apply vertical n u v hu hv
  refine ⟨1-p.1,p.1,by linarith [hp.1.2.1],hp.1.1.le,by ring,?_⟩
  apply Prod.ext
  · change (1-p.1)*(0:ℤ)+p.1*(1:ℤ) = p.1
    simp
  · exact h.symm

theorem avoidHorizontal {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (u v : ℤ) (hu : -(n:ℝ) ≤ u ∧ (u:ℝ) ≤ n+1)
    (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) :
    p.1 ≠ (1-p.2)*u+p.2*v := by
  intro h
  apply hp.2
  apply horizontal n u v hu hv
  refine ⟨1-p.2,p.2,by linarith [hp.1.2.2.2],hp.1.2.2.1.le,by ring,?_⟩
  apply Prod.ext
  · exact h.symm
  · change (1-p.2)*(0:ℤ)+p.2*(1:ℤ) = p.2
    simp

/-- A continuous cut which misses a region has constant strict sign on
each component. The weak sign also holds at every point of its closure. -/
theorem positiveOnClosure {n : ℕ} {p : Point} {f : Point → ℝ}
    (hp : p ∈ openRegions n) (hf : Continuous f)
    (hne : ∀ z ∈ openRegions n, f z ≠ 0) (hpos : 0 < f p) :
    closure (connectedComponentIn (openRegions n) p) ⊆ {z | 0 ≤ f z} := by
  apply closure_minimal _ (isClosed_le continuous_const hf)
  intro z hz
  change 0 ≤ f z
  by_contra! h
  have hzero : (0:ℝ) ∈ Set.Icc (f z) (f p) := ⟨h.le,hpos.le⟩
  obtain ⟨w,hw,hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hz (mem_connectedComponentIn hp) hf.continuousOn hzero
  exact hne w (connectedComponentIn_subset _ _ hw) hw0

def chamber {ι : Type*} (f : ι → Point →ₗ[ℝ] ℝ) (c : ι → ℝ) : Set Point :=
  ⋂ i, {z | c i < f i z}

theorem chamberConvex {ι : Type*} (f : ι → Point →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    Convex ℝ (chamber f c) :=
  convex_iInter (fun i => convex_halfSpace_gt (f i).isLinear (c i))

theorem chamberInComponent {ι : Type*} {f : ι → Point →ₗ[ℝ] ℝ} {c : ι → ℝ}
    {n : ℕ} {p : Point} (hp : p ∈ chamber f c) (h : chamber f c ⊆ openRegions n) :
    chamber f c ⊆ connectedComponentIn (openRegions n) p :=
  (chamberConvex f c).isPreconnected.subset_connectedComponentIn hp h

theorem componentEqualsChamber {ι : Type*} {f : ι → Point →ₗ[ℝ] ℝ} {c : ι → ℝ}
    {n : ℕ} {p : Point} (hp : p ∈ chamber f c) (h : chamber f c ⊆ openRegions n)
    (avoid : ∀ i z, z ∈ openRegions n → f i z ≠ c i) :
    connectedComponentIn (openRegions n) p = chamber f c := by
  apply Set.Subset.antisymm _ (chamberInComponent hp h)
  intro z hz
  apply Set.mem_iInter.mpr
  intro i
  have hpi : c i < f i p := Set.mem_iInter.mp hp i
  have positive := positiveOnClosure (f := fun w => f i w - c i) (h hp)
    ((f i).continuous_of_finiteDimensional.sub continuous_const)
    (fun w hw => sub_ne_zero.mpr (avoid i w hw)) (sub_pos.mpr hpi)
  have weak : 0 ≤ f i z - c i := positive (subset_closure hz)
  exact lt_of_le_of_ne (sub_nonneg.mp weak) (avoid i z (connectedComponentIn_subset _ _ hz)).symm

theorem sideCount_le_vertices (n : ℕ) (p : Point) (v : Finset Point)
    (hull : closure (connectedComponentIn (openRegions n) p) = convexHull ℝ (v : Set Point)) :
    sideCount n p ≤ v.card := by
  unfold sideCount
  rw [hull, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard extremePoints_convexHull_subset

theorem sideCount_eq_vertices (n : ℕ) (p : Point) (v : Finset Point)
    (hull : closure (connectedComponentIn (openRegions n) p) = convexHull ℝ (v : Set Point))
    (corners : (v : Set Point) ⊆ (convexHull ℝ (v : Set Point)).extremePoints ℝ) :
    sideCount n p = v.card := by
  unfold sideCount
  rw [hull, Set.Subset.antisymm extremePoints_convexHull_subset corners,
    Set.encard_coe_eq_coe_finsetCard]

end CrossDrawing

end

section

open OMA.S_oeis_a337641
namespace CrossDigital

/-- The ordinate parameter stays between the first excluded integers,
so every integer cut in the transformed description belongs to the drawing. -/
theorem parameterBounds {n : ℕ} {x y : ℝ} (hx : 0 < x) (hh : x < 1/2)
    (hy : 0 < y ∧ y < 1) {v : ℤ} (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) :
    -(n:ℝ)-1 < (y-x*v)/(1-x) ∧ (y-x*v)/(1-x) < n+2 := by
  have den : 0 < 1-x := by linarith
  constructor
  · apply (lt_div_iff₀ den).mpr
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (show 0 ≤ 1-2*x by linarith),
      mul_le_mul_of_nonneg_left hv.2 hx.le]
  · apply (div_lt_iff₀ den).mpr
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (show 0 ≤ 1-2*x by linarith),
      mul_le_mul_of_nonneg_left hv.1 hx.le]

theorem noIntegerParameter {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (hh : p.1 < 1/2) (v : ℤ) (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) (u : ℤ) :
    (p.2-p.1*v)/(1-p.1) ≠ u := by
  intro he
  have bounds := parameterBounds hp.1.1 hh hp.1.2.2 hv
  rw [he] at bounds
  have lower : -(n:ℤ)-1 < u := by exact_mod_cast bounds.1
  have upper : u < (n:ℤ)+2 := by exact_mod_cast bounds.2
  have iu : -(n:ℤ) ≤ u ∧ u ≤ (n:ℤ)+1 := by omega
  apply CrossDrawing.avoidVertical hp u v (by exact_mod_cast iu) hv
  have eq := (div_eq_iff (show 1-p.1 ≠ 0 by linarith)).mp he
  linarith only [eq]

end CrossDigital

namespace CrossDigital

noncomputable def ordinate (p : Point) (i : ℤ) : ℝ := (p.2+p.1*i)/(1-p.1)

theorem digitalStep {p : Point} (hx : 0 < p.1) (hh : p.1 < 1/2) (i : ℤ) :
    ⌊ordinate p (i+1)⌋ = ⌊ordinate p i⌋ ∨
    ⌊ordinate p (i+1)⌋ = ⌊ordinate p i⌋ + 1 := by
  have den : 0 < 1-p.1 := by linarith
  have delta : ordinate p (i+1) = ordinate p i + p.1/(1-p.1) := by
    unfold ordinate
    push_cast
    ring
  have small : p.1/(1-p.1) < 1 := (div_lt_one den).mpr (by linarith)
  have inc := div_pos hx den
  have lower : ⌊ordinate p i⌋ ≤ ⌊ordinate p (i+1)⌋ :=
    Int.floor_mono (by rw [delta]; linarith)
  have upper : ⌊ordinate p (i+1)⌋ < ⌊ordinate p i⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one (ordinate p i)]
  omega

theorem labelSign {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (hh : p.1 < 1/2) (v : ℤ) (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) (u : ℤ) :
    u ≤ ⌊ordinate p (-v)⌋ ↔ (1-p.1)*u+p.1*v < p.2 := by
  have nonint := noIntegerParameter hp hh v hv u
  have den : 0 < 1-p.1 := by linarith
  rw [Int.le_floor]
  simp only [ordinate,Int.cast_neg,mul_neg,← sub_eq_add_neg]
  constructor
  · intro h
    have lt := lt_of_le_of_ne h nonint.symm
    have := (lt_div_iff₀ den).mp lt
    linarith
  · intro h
    apply le_of_lt
    apply (lt_div_iff₀ den).mpr
    linarith

end CrossDigital

namespace CrossDigital

/-- Eliminate the intercept from all strict strip inequalities at once. -/
theorem slopeFeasible (I : Finset ℤ) (hne : I.Nonempty) (h : ℤ → ℤ) (s : ℝ) :
    (∃ t : ℝ, ∀ i ∈ I, (h i : ℝ) < s*i+t ∧ s*i+t < (h i : ℝ)+1) ↔
    ∀ i ∈ I, ∀ j ∈ I, (h i : ℝ)-h j-1 < s*((i:ℝ)-j) := by
  constructor
  · rintro ⟨t,ht⟩ i hi j hj
    nlinarith only [(ht i hi).1,(ht j hj).2]
  · intro pair
    let lo (i : ℤ) := (h i : ℝ)-s*i
    let up (i : ℤ) := (h i : ℝ)+1-s*i
    obtain ⟨i,hi,hm⟩ := I.exists_max_image lo hne
    obtain ⟨j,hj,hn⟩ := I.exists_min_image up hne
    have gap : lo i < up j := by
      dsimp [lo,up]
      nlinarith only [pair i hi j hj]
    use (lo i + up j)/2
    intro k hk
    have low := hm k hk
    have high := hn k hk
    dsimp [lo,up] at *
    constructor <;> linarith

end CrossDigital

namespace CrossDigital

/-- At a reduced rational slope, residues spanning one full digital strip
fix both intercepts of its vertical section. The extremizing indices
witness necessity, including when several indices share an extremum. -/
theorem rationalSection {I : Finset ℤ} {h : ℤ → ℤ} {a b μ : ℤ}
    (hb : 0<b) (bounds : ∀ i ∈ I, μ+1-b ≤ b*h i-a*i ∧ b*h i-a*i ≤ μ)
    (top : ∃ i ∈ I, b*h i-a*i=μ) (bottom : ∃ i ∈ I, b*h i-a*i=μ+1-b)
    (t : ℝ) :
    (∀ i ∈ I, (h i : ℝ) ≤ ((a:ℝ)/b)*i+t ∧ ((a:ℝ)/b)*i+t ≤ (h i : ℝ)+1) ↔
    (μ:ℝ)/b ≤ t ∧ t ≤ ((μ:ℝ)+1)/b := by
  have pos : 0<(b:ℝ) := by exact_mod_cast hb
  have scale (i : ℤ) :
      ((h i : ℝ) ≤ ((a:ℝ)/b)*i+t ∧ ((a:ℝ)/b)*i+t ≤ (h i : ℝ)+1) ↔
      ((b:ℝ)*h i-a*i ≤ t*b ∧ t*b ≤ (b:ℝ)*h i-a*i+b) := by
    constructor <;> rintro ⟨l,r⟩
    · field_simp [pos] at l r
      constructor <;> linarith
    · constructor <;> field_simp [pos] <;> linarith
  simp_rw [scale]
  rw [div_le_iff₀ pos,le_div_iff₀ pos]
  constructor
  · intro all
    obtain ⟨i,hi,e⟩ := top
    obtain ⟨j,hj,f⟩ := bottom
    rify at e f
    constructor <;> linarith only [(all i hi).1,(all j hj).2,e,f]
  · rintro ⟨l,r⟩ i hi
    obtain ⟨m,n⟩ := bounds i hi
    rify at m n
    constructor <;> linarith

end CrossDigital

namespace CrossDigital

theorem residueCovered {a b : ℤ} (cop : IsCoprime a b) (hb : 0<b) (start r : ℤ) :
    ∃ i : ℤ, start ≤ i ∧ i < start+b ∧ b ∣ a*i+r := by
  obtain ⟨u,v,hu⟩ := cop
  let z := -u*r-start
  refine ⟨start+z%b,by have := Int.emod_nonneg z hb.ne'; omega,
    by have := Int.emod_lt_of_pos z hb; omega, ?_⟩
  use v*r-a*(z/b)
  have hz := Int.emod_add_mul_ediv z b
  have eq : start+z%b = -u*r-b*(z/b) := by dsimp [z] at *; omega
  rw [eq]
  nlinarith only [congrArg (fun w : ℤ => w*r) hu]

theorem fullResidueStrip {a b start μ : ℤ} {I : Finset ℤ} {h : ℤ → ℤ}
    (cop : IsCoprime a b) (hb : 0<b)
    (block : ∀ i, start ≤ i → i < start+b → i ∈ I)
    (bounds : ∀ i ∈ I, μ+1-b ≤ b*h i-a*i ∧ b*h i-a*i ≤ μ) :
    ∀ r, μ+1-b ≤ r → r ≤ μ → ∃ i ∈ I, b*h i-a*i=r := by
  intro r hr hR
  obtain ⟨i,il,ir,k,hk⟩ := residueCovered cop hb start r
  have hi := block i il ir
  refine ⟨i,hi,?_⟩
  have delta : b*h i-a*i-r=b*(h i-k) := by linarith only [hk]
  have ih := bounds i hi
  by_contra! ne
  rcases lt_trichotomy (h i-k) 0 with neg|eq|pos
  · have := mul_le_mul_of_nonneg_left (show h i-k ≤ -1 by omega) hb.le
    linarith only [this,delta,ih.1,hR]
  · rw [eq,mul_zero] at delta
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ h i-k by omega) hb.le
    linarith only [this,delta,ih.2,hr]

end CrossDigital


namespace CrossDigital

theorem pivotSection {a b start : ℤ} {I : Finset ℤ} {h : ℤ → ℤ}
    (cop : IsCoprime a b) (hb : 0<b)
    (block : ∀ i, start ≤ i → i < start+b → i ∈ I)
    {t : ℝ} (inside : ∀ i ∈ I, (h i:ℝ) < ((a:ℝ)/b)*i+t ∧ ((a:ℝ)/b)*i+t < (h i:ℝ)+1) :
    ∃ μ : ℤ, ∀ y : ℝ,
      (∀ i ∈ I, (h i:ℝ) ≤ ((a:ℝ)/b)*i+y ∧ ((a:ℝ)/b)*i+y ≤ (h i:ℝ)+1) ↔
      (μ:ℝ)/b ≤ y ∧ y ≤ ((μ:ℝ)+1)/b := by
  let μ : ℤ := ⌊t*b⌋
  have pos : 0<(b:ℝ) := by exact_mod_cast hb
  have bounds (i : ℤ) (hi : i ∈ I) : μ+1-b ≤ b*h i-a*i ∧ b*h i-a*i ≤ μ := by
    obtain ⟨lo,up⟩ := inside i hi
    field_simp [pos] at lo up
    have low : (μ:ℝ) < ((b*h i-a*i+b : ℤ):ℝ) := by
      push_cast
      linarith only [Int.floor_le (t*b),up]
    have high : b*h i-a*i ≤ ⌊t*b⌋ := by apply Int.le_floor.mpr; push_cast; linarith only [lo]
    have low' : μ < b*h i-a*i+b := by exact_mod_cast low
    omega
  have all := fullResidueStrip cop hb block bounds
  exact ⟨μ,rationalSection hb bounds (all μ (by omega) le_rfl)
    (all (μ+1-b) le_rfl (by omega))⟩

theorem tieSlope {s : ℝ} {i j : ℤ} (h : ℤ → ℤ) (hi : i<j)
    (tie : (h i:ℝ)-s*i=(h j:ℝ)-s*j) : s=((h j:ℝ)-h i)/((j:ℝ)-i) := by
  have pos : (i:ℝ)<j := by exact_mod_cast hi
  apply (eq_div_iff (sub_ne_zero.mpr pos.ne')).mpr
  linarith only [tie]

end CrossDigital

namespace CrossDigital

theorem interlacedSupports {a b μ i j : ℤ} {h : ℤ → ℤ}
    (cop : IsCoprime a b) (hb : 1 < b) (order : i<j)
    (bounds : ∀ k, i ≤ k → k ≤ j → μ+1-b ≤ b*h k-a*k ∧ b*h k-a*k ≤ μ)
    (tie : b*h i-a*i=b*h j-a*j)
    (edge : b*h i-a*i=μ ∨ b*h i-a*i=μ+1-b) :
    ∃ k, i<k ∧ k<j ∧
        b*h k-a*k=2*μ+1-b-(b*h i-a*i) := by
  have mult : b ∣ a*(j-i) := ⟨h j-h i,by linarith only [tie]⟩
  have space := Int.le_of_dvd (show 0 < j-i by omega) (cop.symm.dvd_of_dvd_mul_left mult)
  let I := Finset.Ico i (i+b)
  have block (k : ℤ) (l : i ≤ k) (r : k < i+b) : k ∈ I := Finset.mem_Ico.mpr ⟨l,r⟩
  have bb (k : ℤ) (hk : k ∈ I) := bounds k (Finset.mem_Ico.mp hk).1
    (show k ≤ j by have := (Finset.mem_Ico.mp hk).2; omega)
  let target := 2*μ+1-b-(b*h i-a*i)
  obtain ⟨k,hk,eq⟩ := fullResidueStrip cop (by omega) block bb target
    (by dsimp [target]; omega) (by dsimp [target]; omega)
  obtain ⟨kl,kr⟩ := Finset.mem_Ico.mp hk
  have diff : k ≠ i := by intro e; subst k; dsimp [target] at eq; omega
  exact ⟨k,by omega,by omega,eq⟩

end CrossDigital

namespace CrossDigital

def sectionEnds (I : Finset ℤ) (h : ℤ → ℤ) (s lo hi : ℝ) : Prop :=
  ∀ i ∈ I, (h i : ℝ)-s*i ≤ lo ∧ hi ≤ (h i : ℝ)+1-s*i

/-- A supporting line touching at two positions, with an opposite
contact between them, gives a strict global maximum of section width. -/
theorem widthPeaks {i j k : ℤ} {s t lo hi L H : ℝ} {I : Finset ℤ} {h : ℤ → ℤ}
    (hr : i<k ∧ k<j) (mem : i∈I ∧ k∈I ∧ j∈I) (other : t≠s)
    (ends : sectionEnds I h t L H)
    (contact :
      (((h i:ℝ)-s*i=lo ∧ (h j:ℝ)-s*j=lo ∧ (h k:ℝ)+1-s*k=hi) ∨
       ((h i:ℝ)+1-s*i=hi ∧ (h j:ℝ)+1-s*j=hi ∧ (h k:ℝ)-s*k=lo))) :
    H-L < hi-lo := by
  have ik : (i:ℝ)<k := by exact_mod_cast hr.1
  have kj : (k:ℝ)<j := by exact_mod_cast hr.2
  obtain ⟨li,ui⟩ := ends i mem.1
  obtain ⟨lk,uk⟩ := ends k mem.2.1
  obtain ⟨lj,uj⟩ := ends j mem.2.2
  rcases lt_or_gt_of_ne other with st|st
  · have a := mul_pos (sub_pos.mpr st) (sub_pos.mpr ik)
    have b := mul_pos (sub_pos.mpr st) (sub_pos.mpr kj)
    rcases contact with ⟨e,f,g⟩|⟨e,f,g⟩ <;> nlinarith
  · have a := mul_pos (sub_pos.mpr st) (sub_pos.mpr ik)
    have b := mul_pos (sub_pos.mpr st) (sub_pos.mpr kj)
    rcases contact with ⟨e,f,g⟩|⟨e,f,g⟩ <;> nlinarith

end CrossDigital

namespace CrossDigital

theorem tiedStripDominates {a b μ i j : ℤ} {I : Finset ℤ} {h : ℤ → ℤ}
    (cop : IsCoprime a b) (hb : 1<b) (ord : i<j)
    (block : ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (bounds : ∀ k ∈ I, μ+1-b ≤ b*h k-a*k ∧ b*h k-a*k ≤ μ)
    (tie : b*h i-a*i=b*h j-a*j)
    (edge : b*h i-a*i=μ ∨ b*h i-a*i=μ+1-b) {t L H : ℝ}
    (other : t ≠ (a:ℝ)/b) (ends : sectionEnds I h t L H) : H-L < 1/(b:ℝ) := by
  obtain ⟨k,ik,kj,hk⟩ := interlacedSupports cop hb ord
    (fun v l r => bounds v (block v l r)) tie edge
  have pos : (b:ℝ) ≠ 0 := by exact_mod_cast (show b≠0 by omega)
  have down (v : ℤ) (eq : b*h v-a*v=μ) :
      (h v:ℝ)-(a:ℝ)/b*v=μ/b := by
    rify at eq
    field_simp [pos]
    linarith only [eq]
  have up (v : ℤ) (eq : b*h v-a*v=μ+1-b) :
      (h v:ℝ)+1-(a:ℝ)/b*v=((μ:ℝ)+1)/b := by
    rify at eq
    field_simp [pos]
    linarith only [eq]
  have step := widthPeaks (lo := (μ:ℝ)/b) (hi := ((μ:ℝ)+1)/b) ⟨ik,kj⟩
    ⟨block i le_rfl ord.le,block k ik.le kj.le,block j ord.le le_rfl⟩ other ends
  have final := step (by
    rcases edge with e|e
    · exact Or.inl ⟨down i e,down j (tie.symm.trans e),up k (by omega)⟩
    · exact Or.inr ⟨up i e,up j (tie.symm.trans e),down k (by omega)⟩)
  convert final using 1 <;> ring

end CrossDigital

namespace CrossDigital

theorem reducedTie {s : ℝ} {i j : ℤ} (h : ℤ → ℤ) (order : i<j)
    (range : 0<s ∧ s<1) (tie : (h i:ℝ)-s*i=(h j:ℝ)-s*j) :
    ∃ a b : ℤ, IsCoprime a b ∧ 1<b ∧ b ≤ j-i ∧ s=(a:ℝ)/b := by
  let r := Rat.divInt (h j-h i) (j-i)
  have ds : 0<j-i := by omega
  have hr : s = (r:ℝ) := by
    rw [tieSlope h order tie]
    have nz : ((j-i : ℤ):ℝ) ≠ 0 := by exact_mod_cast ds.ne'
    rw [show r = Rat.divInt (h j-h i) (j-i) by rfl, Rat.cast_divInt_of_ne_zero _ nz]
    push_cast
    rfl
  have den : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have eq : s=(r.num:ℝ)/(r.den:ℤ) := by simpa [Rat.cast_def] using hr
  have div : (r.den:ℤ) ∣ j-i := Rat.den_dvd _ _
  refine ⟨r.num,r.den,r.isCoprime_num_den,?_,Int.le_of_dvd ds div,eq⟩
  by_contra! small
  have one : (r.den:ℤ)=1 := by omega
  rw [one] at eq
  norm_num at eq
  have a : (0:ℤ)<r.num := by exact_mod_cast (show (0:ℝ)<r.num by linarith [range.1])
  have b : r.num < (1:ℤ) := by exact_mod_cast (show (r.num:ℝ)<1 by linarith [range.2])
  omega

end CrossDigital


namespace CrossDigital

theorem activeTiePeak {I : Finset ℤ} {h : ℤ → ℤ} {i j : ℤ} {s t : ℝ}
    (ord : i<j) (block : ∀ k, i ≤ k → k ≤ j → k ∈ I) (range : 0<s ∧ s<1)
    (inside : ∀ k ∈ I, (h k:ℝ)<s*k+t ∧ s*k+t<(h k:ℝ)+1)
    (tie : (h i:ℝ)-s*i=(h j:ℝ)-s*j)
    (ext : (∀ k ∈ I, (h k:ℝ)-s*k ≤ (h i:ℝ)-s*i) ∨
           (∀ k ∈ I, (h i:ℝ)-s*i ≤ (h k:ℝ)-s*k)) :
    ∃ lo hi : ℝ, sectionEnds I h s lo hi ∧
      ∀ s' L H, s'≠s → sectionEnds I h s' L H → H-L < hi-lo := by
  obtain ⟨a,b,cop,hb,dist,rfl⟩ := reducedTie h ord range tie
  have pos : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  let μ : ℤ := ⌊t*b⌋
  have res (k : ℤ) : ((b*h k-a*k:ℤ):ℝ)=((h k:ℝ)-(a:ℝ)/b*k)*b := by
    push_cast
    field_simp [pos.ne']

  have bounds (k : ℤ) (hk : k∈I) : μ+1-b ≤ b*h k-a*k ∧ b*h k-a*k ≤ μ := by
    obtain ⟨l,r⟩ := inside k hk
    field_simp [pos] at l r
    have low : (μ:ℝ) < ((b*h k-a*k+b : ℤ):ℝ) := by
      push_cast
      linarith only [Int.floor_le (t*b),r]
    have high : b*h k-a*k ≤ ⌊t*b⌋ := by apply Int.le_floor.mpr; push_cast; linarith only [l]
    have low' : μ < b*h k-a*k+b := by exact_mod_cast low
    omega
  have full := fullResidueStrip cop (by omega : 0<b)
    (fun k l r => block k l (by omega : k ≤ j)) bounds
  obtain ⟨v,hv,top⟩ := full μ (by omega) le_rfl
  obtain ⟨w,hw,bot⟩ := full (μ+1-b) le_rfl (by omega)
  have bi := bounds i (block i le_rfl ord.le)
  have itie : b*h i-a*i=b*h j-a*j := by
    exact_mod_cast (show ((b*h i-a*i:ℤ):ℝ)=((b*h j-a*j:ℤ):ℝ) by rw [res,res,tie])
  have edge : b*h i-a*i=μ ∨ b*h i-a*i=μ+1-b := by
    rcases ext with e|e
    · have cmp := mul_le_mul_of_nonneg_right (e v hv) pos.le
      rw [← res,← res] at cmp
      have cmp' : b*h v-a*v ≤ b*h i-a*i := by exact_mod_cast cmp
      omega
    · have cmp := mul_le_mul_of_nonneg_right (e w hw) pos.le
      rw [← res,← res] at cmp
      have cmp' : b*h i-a*i ≤ b*h w-a*w := by exact_mod_cast cmp
      omega
  refine ⟨(μ:ℝ)/b,((μ:ℝ)+1)/b,?_,?_⟩
  · intro k hk
    obtain ⟨l,r⟩ := bounds k hk
    rify at l r
    constructor <;> field_simp [pos] <;> linarith
  · intro s' L H other ends
    have win := tiedStripDominates cop hb ord block bounds itie edge other ends
    convert win using 1 <;> ring

end CrossDigital

end

section

namespace CrossEnvelope

/-- Where the maximum is unique, its index is fixed on each connected
set of slopes. Finiteness makes the union of competing loci closed. -/
theorem fixedMax {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (cont : ∀ i, Continuous (f i)) {D : Set ℝ} (conn : IsPreconnected D)
    (unique : ∀ t ∈ D, ∃! i, ∀ j, f j t ≤ f i t)
    {s : ℝ} (hs : s ∈ D) (a : ι) (ha : ∀ j, f j s ≤ f a s) :
    ∀ t ∈ D, ∀ j, f j t ≤ f a t := by
  classical
  let locus (i : ι) : Set ℝ := ⋂ j, {t | f j t ≤ f i t}
  have read {t : ℝ} {i : ι} (ht : t ∈ locus i) (j : ι) : f j t ≤ f i t := (Set.mem_iInter.mp ht) j
  have closed (i : ι) : IsClosed (locus i) := isClosed_iInter fun j => isClosed_le (cont j) (cont i)
  let others := ⋃ i : {i : ι // i ≠ a}, locus i.val
  have hother : IsClosed others := isClosed_iUnion_of_finite fun i => closed i.val
  have cover : D ⊆ locus a ∪ others := by
    intro t ht
    obtain ⟨i,hi,_⟩ := unique t ht
    by_cases e : i=a
    · exact Or.inl (Set.mem_iInter.mpr (e ▸ hi))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,e⟩,Set.mem_iInter.mpr hi⟩)
  intro t ht
  by_contra fail
  have out : t ∉ locus a := fun h => fail (read h)
  obtain ⟨z,hz,za,zo⟩ := isPreconnected_closed_iff.mp conn _ _ (closed a) hother cover
    ⟨s,hs,Set.mem_iInter.mpr ha⟩ ⟨t,ht,(cover ht).resolve_left out⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zo
  obtain ⟨w,_,hw⟩ := unique z hz
  exact i.property ((hw i.val (read hi)).trans (hw a (read za)).symm)

end CrossEnvelope


namespace CrossEnvelope

theorem twoSupports {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (cont : ∀ i, Continuous (f i)) {D : Set ℝ} (conv : Convex ℝ D)
    {p l r : ℝ} (hl : l ∈ D) (hr : r ∈ D) (lp : l<p) (pr : p<r)
    (unique : ∀ t ∈ D, t≠p → ∃! i, ∀ j, f j t ≤ f i t) :
    ∃ a b : ι, ∀ t ∈ D, ∀ j, f j t ≤ max (f a t) (f b t) := by
  obtain ⟨a,ha,_⟩ := unique l hl lp.ne
  obtain ⟨b,hb,_⟩ := unique r hr pr.ne'
  have left := fixedMax f cont (conv.inter (convex_Iio p)).isPreconnected
    (fun t ht => unique t ht.1 ht.2.ne) (show l ∈ D ∩ Set.Iio p from ⟨hl,lp⟩) a ha
  have right := fixedMax f cont (conv.inter (convex_Ioi p)).isPreconnected
    (fun t ht => unique t ht.1 ht.2.ne') (show r ∈ D ∩ Set.Ioi p from ⟨hr,pr⟩) b hb
  refine ⟨a,b,?_⟩
  intro t ht j
  rcases lt_trichotomy t p with h|eq|h
  · exact (left t ⟨ht,h⟩ j).trans (le_max_left ..)
  · subst t
    apply le_trans _ (le_max_left ..)
    have sub : Set.Ioo l p ⊆ {t | f j t ≤ f a t} := by
      intro t h
      exact left t ⟨conv.ordConnected.out hl ht ⟨h.1.le,h.2.le⟩,h.2⟩ j
    have closed := closure_minimal sub (isClosed_le (cont j) (cont a))
    rw [closure_Ioo lp.ne] at closed
    exact closed ⟨lp.le,le_rfl⟩
  · exact (right t ⟨ht,h⟩ j).trans (le_max_right ..)

end CrossEnvelope

namespace CrossEnvelope
open CrossDigital

def slopes (I : Finset ℤ) (h : ℤ → ℤ) : Set ℝ := {s |
  s ∈ Set.Ioo 0 1 ∧ ∃ t : ℝ, ∀ i ∈ I, (h i:ℝ)<s*i+t ∧ s*i+t<(h i:ℝ)+1}

theorem slopesOpen (I : Finset ℤ) (ne : I.Nonempty) (h : ℤ → ℤ) :
    IsOpen (slopes I h) := by
  have eq : slopes I h = Set.Ioo 0 1 ∩ ⋂ i : I, ⋂ j : I,
      {s : ℝ | (h i:ℝ)-h j-1 < s*((i.val:ℝ)-j.val)} := by
    ext s
    simp only [slopes,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,slopeFeasible I ne]
    simp
  rw [eq]
  exact isOpen_Ioo.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.mul continuous_const))

theorem slopesConvex (I : Finset ℤ) (ne : I.Nonempty) (h : ℤ → ℤ) :
    Convex ℝ (slopes I h) := by
  rintro s ⟨ss,es⟩ t ⟨st,et⟩ a b ha hb hab
  refine ⟨(convex_Ioo 0 1) ss st ha hb hab,?_⟩
  apply (slopeFeasible I ne h _).mpr
  intro i hi j hj
  have u := (slopeFeasible I ne h s).mp es i hi j hj
  have v := (slopeFeasible I ne h t).mp et i hi j hj
  change _ < (a*s+b*t)*_
  rcases eq_or_lt_of_le ha with e|e
  · subst a
    simpa [show b=1 by linarith] using v
  · nlinarith only [mul_lt_mul_of_pos_left u e, mul_le_mul_of_nonneg_left v.le hb,
      congrArg (fun w : ℝ => w*((h i:ℝ)-h j-1)) hab]

end CrossEnvelope

namespace CrossEnvelope
open CrossDigital

def contact (I : Finset ℤ) (h : ℤ → ℤ) (s : ℝ) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, i<j ∧ (h i:ℝ)-s*i=(h j:ℝ)-s*j ∧
    ((∀ k ∈ I, (h k:ℝ)-s*k ≤ (h i:ℝ)-s*i) ∨
     (∀ k ∈ I, (h i:ℝ)-s*i ≤ (h k:ℝ)-s*k))

theorem uniqueContact {I : Finset ℤ} {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    {s t : ℝ} (hs : s ∈ slopes I h) (ht : t ∈ slopes I h)
    (cs : contact I h s) (ct : contact I h t) : s=t := by
  have peak (v : ℝ) (hv : v ∈ slopes I h) (cv : contact I h v) :
      ∃ l u, sectionEnds I h v l u ∧
        ∀ v' L H, v'≠v → sectionEnds I h v' L H → H-L<u-l := by
    obtain ⟨i,hi,j,hj,lt,tie,ext⟩ := cv
    obtain ⟨range,y,inside⟩ := hv
    exact activeTiePeak lt (block i hi j hj) range inside tie ext
  obtain ⟨ls,us,es,ws⟩ := peak s hs cs
  obtain ⟨lt,ut,et,wt⟩ := peak t ht ct
  by_contra ne
  exact (lt_asymm (ws t lt ut (Ne.symm ne) et)) (wt s ls us ne es)

end CrossEnvelope


namespace CrossEnvelope

def ordinateLine (h : ℤ → ℤ) (i : ℤ) (s : ℝ) : ℝ := h i-s*i

def signedLine (h : ℤ → ℤ) (f : Bool) (i : ℤ) (s : ℝ) : ℝ :=
  if f then -(ordinateLine h i s) else ordinateLine h i s

theorem supportsOnDomain {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) (f : Bool) :
    ∃ a b : I, ∀ s ∈ slopes I h, ∀ j : I,
      signedLine h f j s ≤ max (signedLine h f a s) (signedLine h f b s) := by
  classical
  obtain ⟨p,hp,pivot⟩ : ∃ p ∈ slopes I h, ∀ s ∈ slopes I h, contact I h s → s=p := by
    by_cases e : ∃ s ∈ slopes I h, contact I h s
    · obtain ⟨p,hp,cp⟩ := e
      exact ⟨p,hp,fun _ hs cs => uniqueContact block hs hp cs cp⟩
    · exact ⟨domain.choose,domain.choose_spec,fun s hs cs => False.elim (e ⟨s,hs,cs⟩)⟩
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp (slopesOpen I ne h) p hp
  have mem (v : ℝ) (hv : |v-p|<ε) := ball ((Metric.mem_ball.trans (by rw [Real.dist_eq])) |>.mpr hv)
  apply twoSupports (fun (i : I) s => signedLine h f i s)
    (fun i => by cases f <;> simp [signedLine,ordinateLine] <;> fun_prop)
    (p := p) (slopesConvex I ne h) (mem (p-ε/2) (by rw [abs_lt]; constructor <;> linarith))
    (mem (p+ε/2) (by rw [abs_lt]; constructor <;> linarith)) (by linarith) (by linarith)
  intro t ht nt
  obtain ⟨i,hi,m⟩ := I.exists_max_image (fun i => signedLine h f i t) ne
  refine ⟨⟨i,hi⟩,fun j => m j j.property,?_⟩
  intro j hj
  apply Subtype.ext
  by_contra diff
  have eq := le_antisymm (m j j.property) (hj ⟨i,hi⟩)
  apply nt (pivot t ht ?_)
  have good (u v : I) (ord : u.val<v.val) (equal : signedLine h f u t = signedLine h f v t)
      (mx : ∀ k : I, signedLine h f k t ≤ signedLine h f u t) : contact I h t := by
    refine ⟨u,u.property,v,v.property,ord,?_,?_⟩
    · cases f <;> simp [signedLine,ordinateLine] at equal <;> linarith only [equal]
    · cases f
      · exact Or.inl (fun k hk => mx ⟨k,hk⟩)
      · exact Or.inr (fun k hk => by have m := mx ⟨k,hk⟩; simp [signedLine,ordinateLine] at m; linarith only [m])
  rcases lt_or_gt_of_ne diff with l|l
  · exact good j ⟨i,hi⟩ l eq hj
  · exact good ⟨i,hi⟩ j l eq.symm (fun k => m k k.property)

end CrossEnvelope


namespace CrossEnvelope

theorem fourOnClosure {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) :
    ∃ a b c d : I, ∀ s ∈ closure (slopes I h), ∀ t : ℝ,
      (∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) ↔
      (max (ordinateLine h a s) (ordinateLine h b s) < t ∧
       t < min (ordinateLine h c s) (ordinateLine h d s)+1) := by
  obtain ⟨a,b,low⟩ := supportsOnDomain ne block domain false
  obtain ⟨c,d,high⟩ := supportsOnDomain ne block domain true
  have cont (k : ℤ) : Continuous (ordinateLine h k) := by unfold ordinateLine; fun_prop
  refine ⟨a,b,c,d,?_⟩
  intro s hs t
  constructor
  · intro all
    exact ⟨max_lt ((all a a.property).1) ((all b b.property).1),by
      rw [← min_add_add_right,lt_min_iff]
      exact ⟨(all c c.property).2,(all d d.property).2⟩⟩
  · rintro ⟨l,u⟩ k hk
    have lc := isClosed_le (cont k) ((cont a).max (cont b))
    have uc := isClosed_le ((cont c).min (cont d)) (cont k)
    have lo : ordinateLine h k s ≤ max (ordinateLine h a s) (ordinateLine h b s) :=
      closure_minimal (fun v hv => low v hv ⟨k,hk⟩) lc hs
    have up : min (ordinateLine h c s) (ordinateLine h d s) ≤ ordinateLine h k s := by
      apply closure_minimal _ uc hs
      intro v hv
      have z := high v hv ⟨k,hk⟩
      change -ordinateLine h k v ≤ max (-ordinateLine h c v) (-ordinateLine h d v) at z
      change min (ordinateLine h c v) (ordinateLine h d v) ≤ ordinateLine h k v
      rcases le_total (ordinateLine h c v) (ordinateLine h d v) with e|e
      · rw [max_eq_left (neg_le_neg e)] at z
        exact (min_le_left ..).trans (neg_le_neg_iff.mp z)
      · rw [max_eq_right (neg_le_neg e)] at z
        exact (min_le_right ..).trans (neg_le_neg_iff.mp z)
    exact ⟨lo.trans_lt l,by linarith only [up,u]⟩

end CrossEnvelope



namespace CrossEnvelope

theorem fourEverywhere {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) :
    ∃ a b c d : I, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t : ℝ,
      (∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) ↔
      (max (ordinateLine h a s) (ordinateLine h b s) < t ∧
       t < min (ordinateLine h c s) (ordinateLine h d s)+1) := by
  obtain ⟨a,b,c,d,eq⟩ := fourOnClosure ne block domain
  let pair (i j : I) := {s : ℝ | ordinateLine h i s < ordinateLine h j s+1}
  have cv (i j : I) : Convex ℝ (pair i j) := by
    intro s hs t ht x y hx hy xy
    change ordinateLine h i s < ordinateLine h j s+1 at hs
    change ordinateLine h i t < ordinateLine h j t+1 at ht
    change ordinateLine h i (x*s+y*t) < ordinateLine h j (x*s+y*t)+1
    unfold ordinateLine at *
    rcases eq_or_lt_of_le hx with z|z
    · subst x
      simpa [show y=1 by linarith] using ht
    · nlinarith only [mul_lt_mul_of_pos_left hs z,mul_le_mul_of_nonneg_left ht.le hy,
        congrArg (fun w : ℝ => w*((h i:ℝ)-h j-1)) xy]
  let D := Set.Ioo (0:ℝ) 1 ∩ (pair a c ∩ pair a d) ∩ (pair b c ∩ pair b d)
  have conn : IsPreconnected D := (((convex_Ioo 0 1).inter ((cv a c).inter (cv a d))).inter
    ((cv b c).inter (cv b d))).isPreconnected
  have fmt (s : ℝ) : s ∈ D ↔ s ∈ Set.Ioo (0:ℝ) 1 ∧
      max (ordinateLine h a s) (ordinateLine h b s) < min (ordinateLine h c s) (ordinateLine h d s)+1 := by
    simp only [D,pair,Set.mem_inter_iff,Set.mem_setOf_eq,← min_add_add_right,max_lt_iff,lt_min_iff]
    tauto
  have inside (s t : ℝ) (ss : s ∈ Set.Ioo (0:ℝ) 1)
      (v : ∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) : s ∈ slopes I h := by
    refine ⟨ss,t,?_⟩
    intro i hi
    have e := v i hi
    unfold ordinateLine at e
    constructor <;> linarith only [e.1,e.2]
  have actual (s : ℝ) (ss : s ∈ slopes I h) : s ∈ D := by
    obtain ⟨y,v⟩ := ss.2
    apply (fmt s).mpr
    refine ⟨ss.1,?_⟩
    apply lt_trans (b := y)
    · rw [max_lt_iff]
      unfold ordinateLine
      constructor <;> linarith only [(v a a.property).1,(v b b.property).1]
    · rw [← min_add_add_right,lt_min_iff]
      unfold ordinateLine
      constructor <;> linarith only [(v c c.property).2,(v d d.property).2]
  have sub := conn.subset_of_closure_inter_subset (slopesOpen I ne h)
    ⟨domain.choose,actual _ domain.choose_spec,domain.choose_spec⟩ (by
      rintro s ⟨hs,ds⟩
      have info := (fmt s).mp ds
      obtain ⟨y,ly,uy⟩ := exists_between info.2
      exact inside s y info.1 ((eq s hs y).mpr ⟨ly,uy⟩))
  refine ⟨a,b,c,d,?_⟩
  intro s ss t
  constructor
  · intro all
    exact (eq s (subset_closure (inside s t ss all)) t).mp all
  · intro sel
    exact (eq s (subset_closure (sub ((fmt s).mpr ⟨ss,sel.1.trans sel.2⟩))) t).mpr sel

end CrossEnvelope

end

section

namespace CrossMidline

def height (x : ℝ) (u v : ℤ) : ℝ := (1-x)*u+x*v

theorem rightLower {n : ℕ} {x : ℝ} (hm : 1/2 ≤ x) (hx : x ≤ 1)
    {u v : ℤ} (hu : -(n:ℤ) ≤ u) (hs : u+v ≤ 0) :
    height x u v ≤ 2*n*(x-1/2) := by
  have hv : v ≤ (n:ℤ) := by omega
  rify at hv hs
  unfold height
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) hs,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*x-1 by linarith)]

theorem rightUpper {n : ℕ} {x : ℝ} (hm : 1/2 ≤ x) (hx : x ≤ 1)
    {u v : ℤ} (hv : -(n:ℤ) ≤ v) (hs : 1 ≤ u+v) :
    1/2-(2*n+1)*(x-1/2) ≤ height x u v := by
  rify at hv hs
  unfold height
  nlinarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*x-1 by linarith)]

theorem reflected (x : ℝ) (u v : ℤ) : height (1-x) v u = height x u v := by
  unfold height
  ring

theorem envelopes {n : ℕ} {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) {u v : ℤ}
    (hu : -(n:ℤ) ≤ u) (hv : -(n:ℤ) ≤ v) :
    (u+v ≤ 0 → height x u v ≤ 2*n*|x-1/2|) ∧
    (1 ≤ u+v → 1/2-(2*n+1)*|x-1/2| ≤ height x u v) := by
  by_cases hm : 1/2 ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    exact ⟨rightLower hm hx.2 hu,rightUpper hm hx.2 hv⟩
  · rw [abs_of_nonpos (by linarith : x-1/2 ≤ 0), ← reflected x u v]
    have shift : -(x-1/2) = (1-x)-1/2 := by ring
    rw [shift,add_comm u v]
    exact ⟨rightLower (by linarith) (by linarith [hx.1]) hv,
      rightUpper (by linarith) (by linarith [hx.1]) hu⟩

end CrossMidline

namespace CrossMidline
open OMA.S_oeis_a337641

theorem envelopeContact (n : ℕ) (x y : ℝ)
    (hl : y = 2*n*|x-1/2|) (hu : y = 1/2-(2*n+1)*|x-1/2|) :
    y = n/(4*n+1) ∧ (x = 2*y ∨ x = 1-2*y) := by
  have den : 0 < 4*(n:ℝ)+1 := by positivity
  have h : (4*(n:ℝ)+1)*|x-1/2| = 1/2 := by linarith only [hl,hu]
  constructor
  · apply (eq_div_iff den.ne').mpr
    rw [hl]
    nlinarith only [congrArg (fun t : ℝ => 2*n*t) h]
  · rcases le_total x (1/2) with hx | hx
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hl h
      linarith only [hl,h]
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hl h
      linarith only [hl,h]

theorem contactDrawn {n : ℕ} (hn : 1 ≤ n) (x y : ℝ)
    (hl : y = 2*n*|x-1/2|) (hu : y = 1/2-(2*n+1)*|x-1/2|) :
    (x,y) ∈ drawing n := by
  obtain ⟨eq,alt⟩ := envelopeContact n x y hl hu
  have den : 0 < 4*(n:ℝ)+1 := by positivity
  have hy : 0 ≤ y := eq ▸ div_nonneg (Nat.cast_nonneg n) den.le
  have hy' : y ≤ 1 := by rw [eq]; apply (div_le_iff₀ den).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have bound : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases alt with h | h
  · apply CrossDrawing.horizontal n 0 2 (by constructor <;> norm_num <;> linarith)
      (by constructor <;> norm_num <;> linarith)
    refine ⟨1-y,y,by linarith,hy,by ring,?_⟩
    apply Prod.ext <;> simp [fromLattice] <;> linarith
  · apply CrossDrawing.horizontal n 1 (-1) (by constructor <;> norm_num <;> linarith)
      (by constructor <;> norm_num <;> linarith)
    refine ⟨1-y,y,by linarith,hy,by ring,?_⟩
    apply Prod.ext <;> simp [fromLattice] <;> linarith

end CrossMidline


namespace CrossMidline

theorem edgeWedge {n : ℕ} {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    (∀ u v : ℤ, -(n:ℤ) ≤ u → u ≤ (n:ℤ)+1 → -(n:ℤ) ≤ v → v ≤ (n:ℤ)+1 →
        (u ≤ 0 → height x u v ≤ y) ∧ (1 ≤ u → y ≤ height x u v)) ↔
    ((n:ℝ)+1)*x ≤ y ∧ y ≤ 1-((n:ℝ)+1)*x := by
  constructor
  · intro h
    have lo := (h 0 ((n:ℤ)+1) (by omega) (by omega) (by omega) (by omega)).1 (by decide)
    have hi := (h 1 (-(n:ℤ)) (by omega) (by omega) (by omega) (by omega)).2 (by decide)
    simp [height] at lo hi
    constructor <;> linarith only [lo,hi]
  · rintro ⟨lo,hi⟩ u v _ _ hv hV
    rify at hv hV
    constructor
    · intro hu
      rify at hu
      unfold height
      nlinarith only [lo,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) hu,
        mul_le_mul_of_nonneg_left hV hx.1]
    · intro hu
      rify at hu
      unfold height
      nlinarith only [hi,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx.2),
        mul_le_mul_of_nonneg_left hv hx.1]

end CrossMidline

namespace CrossMidline

/-- The two faces meeting at the left tip have their relative interiors
on opposite sides of the horizontal-family cut x=2y. -/
theorem leftFacesSeparated {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} :
    (y = -(2*(n:ℝ))*(x-1/2) → y < 1/2+(2*n+1)*(x-1/2) → 2*y < x) ∧
    (y = 1/2+(2*n+1)*(x-1/2) → -(2*(n:ℝ))*(x-1/2) < y → x < 2*y) := by
  constructor <;> intro eq strict <;> linarith only [eq,strict]

theorem rightFacesSeparated {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} :
    (y = 2*(n:ℝ)*(x-1/2) → y < 1/2-(2*n+1)*(x-1/2) → 2*y < 1-x) ∧
    (y = 1/2-(2*n+1)*(x-1/2) → 2*(n:ℝ)*(x-1/2) < y → 1-x < 2*y) := by
  have t := leftFacesSeparated (x := 1-x) (y := y) hn
  have eq : (1-x)-1/2 = -(x-1/2) := by ring
  simpa only [eq,mul_neg,neg_mul,neg_neg,← sub_eq_add_neg] using t

end CrossMidline

end

section

open OMA.S_oeis_a337641
namespace CrossChart
open CrossEnvelope CrossMidline

theorem chartCuts (h : ℤ → ℤ) (k : ℤ) (x y : ℝ) (hx : x<1) :
    (ordinateLine h k (x/(1-x)) < y/(1-x) ↔ height x (h k) (-k) < y) ∧
    (y/(1-x) < ordinateLine h k (x/(1-x))+1 ↔ y < height x (h k+1) (-k)) := by
  have den : 0 < 1-x := by linarith
  unfold ordinateLine height
  push_cast
  constructor <;> field_simp [den] <;> constructor <;> intro H <;> linarith only [H]

theorem fourLines {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) :
    ∃ a b c d : I, ∀ x y : ℝ, 0<x → x<1/2 →
      ((∀ k ∈ I, height x (h k) (-k) < y ∧ y < height x (h k+1) (-k)) ↔
       (height x (h a) (-a.val) < y ∧ height x (h b) (-b.val) < y ∧
       y < height x (h c+1) (-c.val) ∧ y < height x (h d+1) (-d.val))) := by
  obtain ⟨a,b,c,d,all⟩ := fourEverywhere ne block domain
  refine ⟨a,b,c,d,?_⟩
  intro x y xl xr
  have den : 0 < 1-x := by linarith
  have dom : x/(1-x) ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos xl den,(div_lt_one den).mpr (by linarith)⟩
  have e := all _ dom (y/(1-x))
  rw [max_lt_iff,← min_add_add_right,lt_min_iff] at e
  have cc (k : ℤ) := chartCuts h k x y (by linarith : x<1)
  constructor
  · intro v
    obtain ⟨⟨la,lb⟩,lc,ld⟩ := e.mp (fun k hk => ⟨(cc k).1.mpr (v k hk).1,(cc k).2.mpr (v k hk).2⟩)
    exact ⟨(cc a).1.mp la,(cc b).1.mp lb,(cc c).2.mp lc,(cc d).2.mp ld⟩
  · rintro ⟨la,lb,lc,ld⟩ k hk
    have v := e.mpr ⟨⟨(cc a).1.mpr la,(cc b).1.mpr lb⟩,(cc c).2.mpr lc,(cc d).2.mpr ld⟩ k hk
    exact ⟨(cc k).1.mp v.1,(cc k).2.mp v.2⟩

end CrossChart

namespace CrossChart
open CrossDigital CrossEnvelope

noncomputable def indices (n : ℕ) := Finset.Icc (-(n:ℤ)-1) (n:ℤ)
noncomputable def labels (p : Point) (k : ℤ) := ⌊ordinate p k⌋

theorem regionSlope {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (hh : p.1<1/2) :
    p.1/(1-p.1) ∈ slopes (indices n) (labels p) := by
  have den : 0<1-p.1 := by linarith
  refine ⟨⟨div_pos hp.1.1 den,(div_lt_one den).mpr (by linarith)⟩,p.2/(1-p.1),?_⟩
  intro k hk
  obtain ⟨kl,kr⟩ := Finset.mem_Icc.mp hk
  have v : -(n:ℤ) ≤ -k ∧ -k ≤ (n:ℤ)+1 := by omega
  have avoid := noIntegerParameter hp hh (-k) (by exact_mod_cast v) (labels p k)
  have ident : p.1/(1-p.1)*k+p.2/(1-p.1)=ordinate p k := by
    unfold ordinate
    ring
  rw [ident]
  change (⌊ordinate p k⌋:ℝ)<ordinate p k ∧ ordinate p k<(⌊ordinate p k⌋:ℝ)+1
  constructor
  · apply lt_of_le_of_ne (Int.floor_le _)
    intro e
    apply avoid
    simpa [ordinate,labels] using e.symm
  · exact Int.lt_floor_add_one _

theorem regionFourLines {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (hh : p.1<1/2) :
    ∃ a b c d : indices n, ∀ x y : ℝ, 0<x → x<1/2 →
      ((∀ k ∈ indices n, CrossMidline.height x (labels p k) (-k) < y ∧
        y < CrossMidline.height x (labels p k+1) (-k)) ↔
       (CrossMidline.height x (labels p a) (-a.val) < y ∧ CrossMidline.height x (labels p b) (-b.val) < y ∧
       y < CrossMidline.height x (labels p c+1) (-c.val) ∧ y < CrossMidline.height x (labels p d+1) (-d.val))) := by
  apply fourLines _ _ ⟨_,regionSlope hp hh⟩
  · exact ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro i hi j hj k l r
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans l,r.trans (Finset.mem_Icc.mp hj).2⟩

end CrossChart


namespace CrossChart
open CrossDigital CrossMidline

theorem labelsBound {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (hh : p.1<1/2)
    {v : ℤ} (hv : -(n:ℤ) ≤ v ∧ v ≤ (n:ℤ)+1) :
    -(n:ℤ)-1 ≤ labels p (-v) ∧ labels p (-v) ≤ (n:ℤ)+1 := by
  have b := parameterBounds hp.1.1 hh hp.1.2.2 (by exact_mod_cast hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1)
  have lo : -(n:ℤ)-1 ≤ ⌊(p.2-p.1*v)/(1-p.1)⌋ := Int.le_floor.mpr (by exact_mod_cast b.1.le)
  have hi : ⌊(p.2-p.1*v)/(1-p.1)⌋ < (n:ℤ)+2 := Int.floor_lt.mpr (by exact_mod_cast b.2)
  simp [labels,ordinate,← sub_eq_add_neg]
  exact ⟨by omega,by omega⟩

theorem labelsSeparate {n : ℕ} {p z : Point} (hp : p ∈ openRegions n) (hz : z ∈ openRegions n)
    (ph : p.1<1/2) (zh : z.1<1/2) :
    (∀ k ∈ indices n, labels p k = labels z k) ↔
    (∀ u v : ℤ, -(n:ℤ) ≤ u → u ≤ (n:ℤ)+1 → -(n:ℤ) ≤ v → v ≤ (n:ℤ)+1 →
      (height p.1 u v < p.2 ↔ height z.1 u v < z.2)) := by
  constructor
  · intro same u v ul ur vl vr
    have hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1 := by exact_mod_cast And.intro vl vr
    have eq := same (-v) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    change ⌊ordinate p (-v)⌋ = ⌊ordinate z (-v)⌋ at eq
    exact (labelSign hp ph v hv u).symm.trans ((eq ▸ Iff.rfl : u ≤ ⌊ordinate p (-v)⌋ ↔ u ≤ ⌊ordinate z (-v)⌋).trans (labelSign hz zh v hv u))
  · intro same k hk
    obtain ⟨kl,kr⟩ := Finset.mem_Icc.mp hk
    have v : -(n:ℤ) ≤ -k ∧ -k ≤ (n:ℤ)+1 := by omega
    have lp := labelsBound hp ph v
    have lz := labelsBound hz zh v
    simp only [neg_neg] at lp lz
    have sign (u : ℤ) (ul : -(n:ℤ) ≤ u) (ur : u ≤ (n:ℤ)+1) :
        u ≤ labels p k ↔ u ≤ labels z k := by
      have hv : -(n:ℝ) ≤ ((-k:ℤ):ℝ) ∧ ((-k:ℤ):ℝ) ≤ n+1 := by exact_mod_cast v
      simpa [labels] using ((labelSign hp ph (-k) hv u).trans
        ((same u (-k) ul ur v.1 v.2).trans (labelSign hz zh (-k) hv u).symm))
    rcases lt_trichotomy (labels p k) (labels z k) with h|h|h
    · have := sign (labels z k) (by omega) lz.2
      omega
    · exact h
    · have := sign (labels p k) (by omega) lp.2
      omega

end CrossChart


namespace CrossChart
open CrossDigital CrossMidline

theorem labelStrip {n : ℕ} {p z : Point} (hz : z ∈ openRegions n)
    (zh : z.1 < 1/2) {k : ℤ} (hk : k ∈ indices n) :
    labels p k = labels z k ↔
    height z.1 (labels p k) (-k) < z.2 ∧ z.2 < height z.1 (labels p k+1) (-k) := by
  have den : 0 < 1-z.1 := by linarith
  have strip : ((labels p k : ℝ) < ordinate z k ∧ ordinate z k < (labels p k : ℝ)+1) ↔
      height z.1 (labels p k) (-k) < z.2 ∧ z.2 < height z.1 (labels p k+1) (-k) := by
    unfold ordinate height
    rw [lt_div_iff₀ den,div_lt_iff₀ den]
    push_cast
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]
  rw [← strip]
  obtain ⟨kl,kr⟩ := Finset.mem_Icc.mp hk
  have v : -(n:ℤ) ≤ -k ∧ -k ≤ (n:ℤ)+1 := by omega
  have avoid := noIntegerParameter hz zh (-k) (by exact_mod_cast v) (labels z k)
  constructor
  · intro eq
    rw [eq]
    refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_,Int.lt_floor_add_one _⟩
    intro same
    apply avoid
    simpa [ordinate,labels] using same.symm
  · intro h
    exact (Int.floor_eq_iff.mpr ⟨h.1.le,h.2⟩).symm

end CrossChart

namespace CrossChart
open CrossMidline

theorem fourCutsDetermineSigns {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (ph : p.1<1/2) :
    ∃ a b c d : indices n, ∀ z ∈ openRegions n, z.1<1/2 →
      ((∀ u v : ℤ, -(n:ℤ) ≤ u → u ≤ (n:ℤ)+1 → -(n:ℤ) ≤ v → v ≤ (n:ℤ)+1 →
        (height p.1 u v < p.2 ↔ height z.1 u v < z.2)) ↔
      (height z.1 (labels p a) (-a.val) < z.2 ∧ height z.1 (labels p b) (-b.val) < z.2 ∧
        z.2 < height z.1 (labels p c+1) (-c.val) ∧ z.2 < height z.1 (labels p d+1) (-d.val))) := by
  obtain ⟨a,b,c,d,cuts⟩ := regionFourLines hp ph
  refine ⟨a,b,c,d,?_⟩
  intro z hz zh
  rw [← labelsSeparate hp hz ph zh, ← cuts _ _ hz.1.1 zh]
  exact forall_congr' fun k => forall_congr' fun hk => labelStrip hz zh hk

end CrossChart

end

section

open OMA.S_oeis_a337641
namespace CrossSegments

/-- Endpoints strictly in perpendicular arms cannot cut the central open square. -/
theorem mixedArms {x y u v : ℤ}
    (hx : x ≤ -1 ∨ 2 ≤ x) (hy : 0 ≤ y ∧ y ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : v ≤ -1 ∨ 2 ≤ v)
    {p : Point} (hp : p ∈ segment ℝ (fromLattice (x,y)) (fromLattice (u,v))) :
    ¬ (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  change ¬ (0 < a*(x:ℝ)+b*(u:ℝ) ∧ a*(x:ℝ)+b*(u:ℝ) < 1 ∧
    0 < a*(y:ℝ)+b*(v:ℝ) ∧ a*(y:ℝ)+b*(v:ℝ) < 1)
  rintro ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨hy₀,hy₁⟩ := hy
  obtain ⟨hu₀,hu₁⟩ := hu
  rcases hx with hx | hx <;> rcases hv with hv | hv <;>
    rify at hx hv hy₀ hy₁ hu₀ hu₁ <;>
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hv hb,
      mul_le_mul_of_nonneg_left hy₀ ha, mul_le_mul_of_nonneg_left hy₁ ha,
      mul_le_mul_of_nonneg_left hu₀ hb, mul_le_mul_of_nonneg_left hu₁ hb]

end CrossSegments

namespace CrossSegments

theorem commonStrip {n : ℕ} {x y u v : ℤ} {p : Point}
    (h : segment ℝ (fromLattice (x,y)) (fromLattice (u,v)) ⊆ cross n)
    (hp : p ∈ segment ℝ (fromLattice (x,y)) (fromLattice (u,v)))
    (hs : 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) :
    ((0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1)) ∨
    ((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ u ∧ u ≤ 1)) := by
  have endpoints (i j : ℤ) (hc : fromLattice (i,j) ∈ cross n) :
      (0 ≤ j ∧ j ≤ 1) ∨ (0 ≤ i ∧ i ≤ 1) := by
    rcases hc with hc | hc
    · left
      exact_mod_cast (show  0 ≤ (j : ℝ) ∧ (j : ℝ) ≤ 1 from hc.2.2)
    · right
      exact_mod_cast (show 0 ≤ (i : ℝ) ∧ (i : ℝ) ≤ 1 from hc.2.2)
  have e := endpoints x y (h (left_mem_segment ℝ _ _))
  have f := endpoints u v (h (right_mem_segment ℝ _ _))
  by_contra bad
  rcases e with e | e <;> rcases f with f | f
  · exact bad (Or.inl ⟨e,f⟩)
  · exact mixedArms (by omega) e f (by omega) hp hs
  · have rev : p ∈ segment ℝ (fromLattice (u,v)) (fromLattice (x,y)) := by
      rwa [segment_symm]
    exact mixedArms (by omega) f e (by omega) rev hs
  · exact bad (Or.inr ⟨e,f⟩)

end CrossSegments


namespace CrossSegments

theorem interpolate {i j : ℤ} {a b s t x y : ℝ}
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1)
    (hab : a+b=1) (hx : x=a*i+b*j) (hy : y=a*s+b*t)
    (hin : 0<x ∧ x<1) :
    y=(1-x)*s+x*t ∨ y=(1-x)*t+x*s := by
  have ei : i=0 ∨ i=1 := by omega
  have ej : j=0 ∨ j=1 := by omega
  rcases ei with rfl | rfl <;> rcases ej with rfl | rfl <;> norm_num at hx
  · linarith [hin.1]
  · left
    have ha : a=1-x := by linarith
    rw [hy,ha,hx]
  · right
    have hb : b=1-x := by linarith
    rw [hy,hb,hx]
    ring
  · linarith [hin.2]

end CrossSegments

namespace CrossSegments

theorem drawingCut {n : ℕ} {p : Point} (hp : p ∈ drawing n)
    (hs : 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) :
    ∃ i j : ℤ, (-(n:ℝ) ≤ i ∧ (i:ℝ) ≤ n+1) ∧ (-(n:ℝ) ≤ j ∧ (j:ℝ) ≤ n+1) ∧
      (p.2=(1-p.1)*i+p.1*j ∨ p.1=(1-p.2)*i+p.2*j) := by
  obtain ⟨⟨x,y⟩,⟨u,v⟩,_,h,hp⟩ := hp
  have bounds (i j : ℤ) (hc : fromLattice (i,j) ∈ cross n) :
      (-(n:ℝ) ≤ i ∧ (i:ℝ) ≤ n+1) ∧ (-(n:ℝ) ≤ j ∧ (j:ℝ) ≤ n+1) := by
    rcases hc with hc | hc <;> simp [fromLattice] at hc <;>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hc <;> rify at h₃ h₄ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have e := bounds x y (h (left_mem_segment ℝ _ _))
  have f := bounds u v (h (right_mem_segment ℝ _ _))
  have c := commonStrip h hp hs
  obtain ⟨a,b,_,_,hab,eq⟩ := hp
  have hx : p.1=a*x+b*u := congrArg Prod.fst eq.symm
  have hy : p.2=a*y+b*v := congrArg Prod.snd eq.symm
  rcases c with c | c
  · rcases interpolate c.1 c.2 hab hy hx hs.2.2 with l | l
    · exact ⟨x,u,e.1,f.1,Or.inr l⟩
    · exact ⟨u,x,f.1,e.1,Or.inr l⟩
  · rcases interpolate c.1 c.2 hab hx hy ⟨hs.1,hs.2.1⟩ with l | l
    · exact ⟨y,v,e.2,f.2,Or.inl l⟩
    · exact ⟨v,y,f.2,e.2,Or.inl l⟩

end CrossSegments

end

section

namespace CrossWitness

abbrev Point := ℤ × ℤ × ℤ
def vertices : List Point :=
  [(24,6,59),(11,3,27),(24,7,59),(13,4,33),(11,3,28),(35,9,89),(4,1,10)]

def sample : Point := (18,5,45)

def value (u v : ℤ) (flip : Bool) (p : Point) : ℤ :=
  let (x,y,d) := p
  if flip then (u-v)*y+x-u*d else (u-v)*x+y-u*d

def lineCheck (u v : ℤ) (flip : Bool) : Bool :=
  let t := value u v flip sample
  t != 0 && vertices.all (fun p => decide (0 ≤ t * value u v flip p))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem allLines :
    (List.range 20).all (fun i => (List.range 20).all (fun j =>
      [false,true].all (fun f => lineCheck ((i:ℤ)-9) ((j:ℤ)-9) f))) = true := by
  decide +kernel

def supports : List (ℤ × ℤ × Bool) :=
  [(-6,9,false),(5,-7,false),(1,-4,true),(-5,8,false),
   (6,-9,false),(1,-5,true),(0,4,true)]

def edgeCheck (i : Nat) : Bool := Id.run do
  let (u,v,f) := supports[i]!
  let a := vertices[i]!
  let b := vertices[(i+1)%7]!
  return decide (-9 ≤ u ∧ u ≤ 10 ∧ -9 ≤ v ∧ v ≤ 10) &&
    value u v f a == 0 && value u v f b == 0 &&
    ((List.range 7).all fun j =>
      j == i || j == (i+1)%7 || value u v f (vertices[j]!) != 0)

theorem sevenExposedEdges : (List.range 7).all edgeCheck = true := by decide +kernel

def inward (i : ℕ) (p : Point) : ℤ :=
  let (u,v,f) := supports[i]!
  value u v f sample * value u v f p

/-- The negative sum of the two adjacent inward slacks exposes vertex i.
Every vertex denominator is positive, so its homogeneous numerator
has the same sign as the affine functional on the rational point. -/
def cornerTest (i : ℕ) : Bool :=
  (List.range 7).all fun j =>
    let p := vertices[j]!
    let numerator := -(inward ((i+6)%7) p + inward i p)
    decide (0 < p.2.2) &&
      (if i == j then numerator == 0 else decide (numerator < 0))

theorem sevenExposingFunctionals : (List.range 7).all cornerTest = true := by decide +kernel

noncomputable def coordinates (p : Point) : ℝ × ℝ :=
  ((p.1:ℝ)/p.2.2, (p.2.1:ℝ)/p.2.2)

def affineValue (u v : ℤ) (flip : Bool) (z : ℝ × ℝ) : ℝ :=
  if flip then ((u:ℝ)-v)*z.2+z.1-u else ((u:ℝ)-v)*z.1+z.2-u

theorem value_coordinates (u v : ℤ) (flip : Bool) (p : Point) (hd : 0 < p.2.2) :
    affineValue u v flip (coordinates p) = (value u v flip p : ℝ) / p.2.2 := by
  obtain ⟨x,y,d⟩ := p
  change 0 < d at hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  cases flip <;> simp [affineValue,coordinates,value] <;> field_simp <;> ring

theorem vertexHalfplanes (i j : ℕ) (hi : i < 20) (hj : j < 20) (f : Bool)
    (p : Point) (hp : p ∈ vertices) (hd : 0 < p.2.2) :
    0 ≤ affineValue ((i:ℤ)-9) ((j:ℤ)-9) f (coordinates sample) *
        affineValue ((i:ℤ)-9) ((j:ℤ)-9) f (coordinates p) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allLines i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
    f (by cases f <;> simp)
  simp only [lineCheck, Bool.and_eq_true] at h
  have hprod := of_decide_eq_true (List.all_eq_true.mp h.2 p hp)
  rw [value_coordinates _ _ _ _ (by decide), value_coordinates _ _ _ _ hd, div_mul_div_comm]
  exact div_nonneg (by exact_mod_cast hprod) (mul_nonneg (by norm_num [sample]) (by exact_mod_cast hd.le))

noncomputable def realVertices : Finset (ℝ × ℝ) := by
  classical
  exact (vertices.map coordinates).toFinset

theorem realVertices_card : realVertices.card = 7 := by
  classical
  have distinct : (vertices.map coordinates).Nodup := by
    norm_num [vertices, coordinates, List.nodup_cons, Prod.mk.injEq]
  exact (List.toFinset_card_of_nodup distinct).trans (by rfl)

end CrossWitness

end

section

open OMA.S_oeis_a337641
namespace CrossWitness

theorem sampleMissesCut (u v : ℤ) (hu : -9 ≤ u ∧ u ≤ 10) (hv : -9 ≤ v ∧ v ≤ 10)
    (f : Bool) : affineValue u v f (coordinates sample) ≠ 0 := by
  let i := (u+9).toNat
  let j := (v+9).toNat
  have hi : i < 20 := by dsimp [i]; omega
  have hj : j < 20 := by dsimp [j]; omega
  have ei : (i:ℤ)-9 = u := by dsimp [i]; omega
  have ej : (j:ℤ)-9 = v := by dsimp [j]; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allLines i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
    f (by cases f <;> simp)
  rw [ei,ej] at h
  simp only [lineCheck, Bool.and_eq_true] at h
  have hn : value u v f sample ≠ 0 := by simpa using h.1
  rw [value_coordinates _ _ _ _ (by decide)]
  exact div_ne_zero (by exact_mod_cast hn) (by norm_num [sample])

theorem sampleInRegion : coordinates sample ∈ openRegions 9 := by
  have inside : 0 < (coordinates sample).1 ∧ (coordinates sample).1 < 1 ∧
      0 < (coordinates sample).2 ∧ (coordinates sample).2 < 1 := by
    norm_num [sample,coordinates]
  refine ⟨inside,?_⟩
  intro hd
  obtain ⟨u,v,hu,hv,h⟩ := CrossSegments.drawingCut hd inside
  have bu : -9 ≤ u ∧ u ≤ 10 := by norm_num at hu; exact_mod_cast hu
  have bv : -9 ≤ v ∧ v ≤ 10 := by norm_num at hv; exact_mod_cast hv
  rcases h with h | h
  · apply sampleMissesCut u v bu bv false
    simp only [affineValue, Bool.false_eq_true, if_false]
    linarith only [h]
  · apply sampleMissesCut u v bu bv true
    simp only [affineValue, if_true]
    linarith only [h]

end CrossWitness

end

section

open OMA.S_oeis_a337641
namespace CrossWitness

theorem closureHalfplane (u v : ℤ) (hu : -9 ≤ u ∧ u ≤ 10) (hv : -9 ≤ v ∧ v ≤ 10)
    (f : Bool) :
    closure (connectedComponentIn (openRegions 9) (coordinates sample)) ⊆
      {z | 0 ≤ affineValue u v f (coordinates sample) * affineValue u v f z} := by
  have bu : -(9:ℝ) ≤ u ∧ (u:ℝ) ≤ (9:ℝ)+1 := by norm_num; exact_mod_cast hu
  have bv : -(9:ℝ) ≤ v ∧ (v:ℝ) ≤ (9:ℝ)+1 := by norm_num; exact_mod_cast hv
  have hs := sampleMissesCut u v hu hv f
  apply CrossDrawing.positiveOnClosure sampleInRegion
  · cases f <;> simp [affineValue] <;> fun_prop
  · intro z hz
    apply mul_ne_zero hs
    cases f
    · intro h
      apply CrossDrawing.avoidVertical hz u v bu bv
      simp [affineValue] at h
      linarith only [h]
    · intro h
      apply CrossDrawing.avoidHorizontal hz u v bu bv
      simp [affineValue] at h
      linarith only [h]
  · exact mul_self_pos.mpr hs

end CrossWitness



namespace CrossWitness

def edgeValue (i : ℕ) (z : ℝ × ℝ) : ℝ :=
  let (u,v,f) := supports[i]!
  affineValue u v f z

theorem adjacentEdgesMeet (i : Fin 7) (z : ℝ × ℝ)
    (hprev : edgeValue ((i.val+6)%7) z = 0) (hnext : edgeValue i.val z = 0) :
    z = coordinates (vertices[i.val]!) := by
  obtain ⟨x,y⟩ := z
  fin_cases i <;>
    norm_num [edgeValue,supports,affineValue,vertices,coordinates] at hprev hnext ⊢ <;>
    constructor <;> linarith only [hprev,hnext]

theorem cornerOnBothEdges (i : Fin 7) :
    edgeValue ((i.val+6)%7) (coordinates vertices[i.val]!) = 0 ∧
    edgeValue i.val (coordinates vertices[i.val]!) = 0 := by
  fin_cases i <;> norm_num [edgeValue,supports,affineValue,vertices,coordinates]

end CrossWitness


namespace CrossWitness

theorem onlyNeighborIntersections (i j : Fin 7) (z : ℝ × ℝ)
    (h : ∀ k : Fin 7, 0 ≤ edgeValue k.val (coordinates sample) * edgeValue k.val z)
    (hi : edgeValue i.val z = 0) (hj : edgeValue j.val z = 0) (hne : i ≠ j) :
    (i.val+1)%7 = j.val ∨ (j.val+1)%7 = i.val := by
  obtain ⟨x,y⟩ := z
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  have h₆ := h 6
  norm_num [edgeValue,supports,coordinates,sample,affineValue] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  fin_cases i <;> fin_cases j <;>
    first | contradiction | norm_num [edgeValue,supports,affineValue] at hi hj ⊢ <;>
    linarith only [hi,hj,h₀,h₁,h₂,h₃,h₄,h₅,h₆]

end CrossWitness

end

section

namespace CrossWitness

noncomputable def corner (i : ℕ) := coordinates vertices[i]!

def turnAt (a b z : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)

def fanTriangle (i : ℕ) (z : ℝ × ℝ) : Prop :=
  0 ≤ turnAt (corner 0) (corner i) z ∧
  0 ≤ turnAt (corner i) (corner (i+1)) z ∧
  0 ≤ turnAt (corner (i+1)) (corner 0) z

theorem fanCovers (z : ℝ × ℝ)
    (h : ∀ k : Fin 7, 0 ≤ edgeValue k.val (coordinates sample) * edgeValue k.val z) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ fanTriangle i z := by
  obtain ⟨x,y⟩ := z
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  have h₆ := h 6
  norm_num [edgeValue,supports,coordinates,sample,affineValue] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  by_cases d₂ : turnAt (corner 0) (corner 2) (x,y) ≤ 0
  · use 1
    norm_num [fanTriangle,turnAt,corner,coordinates,vertices] at * <;> (repeat' apply And.intro) <;> linarith
  by_cases d₃ : turnAt (corner 0) (corner 3) (x,y) ≤ 0
  · use 2
    norm_num [fanTriangle,turnAt,corner,coordinates,vertices] at * <;> (repeat' apply And.intro) <;> linarith
  by_cases d₄ : turnAt (corner 0) (corner 4) (x,y) ≤ 0
  · use 3
    norm_num [fanTriangle,turnAt,corner,coordinates,vertices] at * <;> (repeat' apply And.intro) <;> linarith
  by_cases d₅ : turnAt (corner 0) (corner 5) (x,y) ≤ 0
  · use 4
    norm_num [fanTriangle,turnAt,corner,coordinates,vertices] at * <;> (repeat' apply And.intro) <;> linarith
  use 5
  norm_num [fanTriangle,turnAt,corner,coordinates,vertices] at * <;> (repeat' apply And.intro) <;> linarith

end CrossWitness


namespace CrossWitness

theorem triangleInConvex {s : Set (ℝ × ℝ)} (hc : Convex ℝ s)
    (a b c z : ℝ × ℝ) (ha : a ∈ s) (hb : b ∈ s) (hc' : c ∈ s)
    (hd : 0 < turnAt a b c) (hz₁ : 0 ≤ turnAt a b z)
    (hz₂ : 0 ≤ turnAt b c z) (hz₃ : 0 ≤ turnAt c a z) : z ∈ s := by
  let d := turnAt a b c
  let w : Fin 3 → ℝ := ![turnAt b c z / d, turnAt c a z / d, turnAt a b z / d]
  let pts : Fin 3 → ℝ × ℝ := ![a,b,c]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w,d] <;> positivity
  have hs : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three,w,d]
    field_simp [hd.ne']
    unfold turnAt
    ring
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ s := by
    intro i _
    fin_cases i <;> simp [pts,ha,hb,hc']
  have hm := hc.sum_mem hw hs hp
  have heq : (∑ i : Fin 3, w i • pts i) = z := by
    apply Prod.ext <;> simp [Fin.sum_univ_three,w,pts,d,Prod.smul_fst,Prod.smul_snd] <;>
      field_simp [hd.ne'] <;> unfold turnAt <;> ring
  rwa [heq] at hm

end CrossWitness

namespace CrossWitness

theorem closureInHull :
    closure (connectedComponentIn (OMA.S_oeis_a337641.openRegions 9) (coordinates sample)) ⊆
      convexHull ℝ (realVertices : Set (ℝ × ℝ)) := by
  intro z hz
  have h (k : Fin 7) : 0 ≤ edgeValue k.val (coordinates sample) * edgeValue k.val z := by
    fin_cases k <;> simp only [edgeValue,supports,List.getElem!_cons_zero,List.getElem!_cons_succ]
    all_goals apply closureHalfplane _ _ (by decide) (by decide) _ hz
  obtain ⟨i,hi,hj,hz₁,hz₂,hz₃⟩ := fanCovers z h
  have hv (j : ℕ) (hj : j < 7) : corner j ∈ convexHull ℝ (realVertices : Set (ℝ × ℝ)) := by
    apply subset_convexHull
    interval_cases j <;> simp [realVertices,corner,vertices]
  apply triangleInConvex (convex_convexHull ℝ _) _ _ _ z (hv 0 (by decide))
    (hv i (by omega)) (hv (i+1) (by omega)) _ hz₁ hz₂ hz₃
  interval_cases i <;> norm_num [corner,vertices,coordinates,turnAt]

end CrossWitness

end

section

namespace CrossWitness

theorem affineMix (u v : ℤ) (f : Bool) (a b : ℝ) (x y : ℝ × ℝ)
    (hab : a+b=1) :
    affineValue u v f (a • x + b • y) =
    a * affineValue u v f x + b * affineValue u v f y := by
  cases f <;> simp [affineValue] <;> nlinarith [congrArg (fun t : ℝ => t*(u:ℝ)) hab]

def weakSide (u v : ℤ) (f : Bool) : Set (ℝ × ℝ) :=
  {z | 0 ≤ affineValue u v f (coordinates sample) * affineValue u v f z}

theorem weakSideConvex (u v : ℤ) (f : Bool) : Convex ℝ (weakSide u v f) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ _ * affineValue u v f (a • x + b • y)
  rw [affineMix _ _ _ _ _ _ _ hab, mul_add, mul_left_comm _ a, mul_left_comm _ b]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem hullWeakSide (u v : ℤ) (hu : -9 ≤ u ∧ u ≤ 10) (hv : -9 ≤ v ∧ v ≤ 10)
    (f : Bool) : convexHull ℝ (realVertices : Set (ℝ × ℝ)) ⊆ weakSide u v f := by
  apply convexHull_min _ (weakSideConvex u v f)
  intro z hz
  classical
  change z ∈ (vertices.map coordinates).toFinset at hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  have hd : 0 < p.2.2 := by
    simp [vertices] at hp
    rcases hp with h|h|h|h|h|h|h <;> subst p <;> decide
  let i := (u+9).toNat
  let j := (v+9).toNat
  have hi : i < 20 := by dsimp [i]; omega
  have hj : j < 20 := by dsimp [j]; omega
  have ei : (i:ℤ)-9=u := by dsimp [i]; omega
  have ej : (j:ℤ)-9=v := by dsimp [j]; omega
  exact ei ▸ ej ▸ vertexHalfplanes i j hi hj f p hp hd

end CrossWitness

namespace CrossWitness

theorem hullInSquare : convexHull ℝ (realVertices : Set (ℝ × ℝ)) ⊆
    Set.Icc (0,0) (1,1) := by
  apply convexHull_min _ (convex_Icc _ _)
  intro z hz
  classical
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  simp [vertices] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p <;>
    norm_num [coordinates,Set.mem_Icc,Prod.le_def]

theorem radiusInRegion {y : ℝ × ℝ} (hy : y ∈ convexHull ℝ (realVertices : Set (ℝ × ℝ))) :
    openSegment ℝ (coordinates sample) y ⊆ OMA.S_oeis_a337641.openRegions 9 := by
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  have ht := hullInSquare hy
  change (0 ≤ y.1 ∧ 0 ≤ y.2) ∧ y.1 ≤ 1 ∧ y.2 ≤ 1 at ht
  let z := a • coordinates sample + b • y
  have hs : 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 := by
    dsimp [z,coordinates,sample]
    norm_num
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [mul_nonneg hb.le ht.1.1,mul_nonneg hb.le ht.1.2,
      mul_le_mul_of_nonneg_left ht.2.1 hb.le,mul_le_mul_of_nonneg_left ht.2.2 hb.le]
  refine ⟨hs,?_⟩
  intro hd
  obtain ⟨u,v,hu,hv,he⟩ := CrossSegments.drawingCut hd hs
  have bu : -9 ≤ u ∧ u ≤ 10 := by norm_num at hu; exact_mod_cast hu
  have bv : -9 ≤ v ∧ v ≤ 10 := by norm_num at hv; exact_mod_cast hv
  have pos (f : Bool) : affineValue u v f z ≠ 0 := by
    have h₁ := mul_self_pos.mpr (sampleMissesCut u v bu bv f)
    have h₂ := hullWeakSide u v bu bv f hy
    change 0 ≤ affineValue u v f (coordinates sample) * affineValue u v f y at h₂
    intro h
    change affineValue u v f (a • coordinates sample + b • y) = 0 at h
    rw [affineMix _ _ _ _ _ _ _ hab] at h
    nlinarith only [mul_pos ha h₁,mul_nonneg hb.le h₂,congrArg (fun t : ℝ => affineValue u v f (coordinates sample)*t) h]
  rcases he with he | he
  · apply pos false
    simp [affineValue]
    linarith only [he]
  · apply pos true
    simp [affineValue]
    linarith only [he]

end CrossWitness

namespace CrossWitness

theorem closureEqHull :
    closure (connectedComponentIn (OMA.S_oeis_a337641.openRegions 9) (coordinates sample)) =
    convexHull ℝ (realVertices : Set (ℝ × ℝ)) := by
  apply closureInHull.antisymm
  intro y hy
  let x := coordinates sample
  let r := openSegment ℝ x y
  have left : x ∈ closure r := segment_subset_closure_openSegment (left_mem_segment ..)
  have right : y ∈ closure r := segment_subset_closure_openSegment (right_mem_segment ..)
  have connected : IsPreconnected (insert x r) :=
    (convex_openSegment (𝕜 := ℝ) x y).isPreconnected.subset_closure
      (Set.subset_insert ..) (Set.insert_subset left subset_closure)
  have sub := connected.subset_connectedComponentIn (Set.mem_insert x r)
    (Set.insert_subset sampleInRegion (radiusInRegion hy))
  exact closure_mono ((Set.subset_insert x r).trans sub) right

end CrossWitness

end

section

open OMA.S_oeis_a337641
namespace CrossCells
open CrossWitness (affineValue affineMix)

abbrev Endpoint (n : ℕ) := {u : ℤ // -(n:ℝ) ≤ u ∧ (u:ℝ) ≤ n+1}

def sameCell (n : ℕ) (p : Point) : Set Point := {z |
  (0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1) ∧
  ∀ u v : Endpoint n, ∀ f : Bool, 0 < affineValue u v f p * affineValue u v f z}

theorem miss {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (u v : Endpoint n) (f : Bool) : affineValue u v f p ≠ 0 := by
  cases f <;> intro h
  · apply CrossDrawing.avoidVertical hp u v u.property v.property
    simp [affineValue] at h
    linarith only [h]
  · apply CrossDrawing.avoidHorizontal hp u v u.property v.property
    simp [affineValue] at h
    linarith only [h]

theorem cellSubset (n : ℕ) (p : Point) : sameCell n p ⊆ openRegions n := by
  rintro z ⟨inside,sign⟩
  refine ⟨inside,?_⟩
  intro hd
  obtain ⟨u,v,hu,hv,h|h⟩ := CrossSegments.drawingCut hd inside
  · have pos := sign ⟨u,hu⟩ ⟨v,hv⟩ false
    have zero : affineValue u v false z = 0 := by simp [affineValue]; linarith only [h]
    simp [zero] at pos
  · have pos := sign ⟨u,hu⟩ ⟨v,hv⟩ true
    have zero : affineValue u v true z = 0 := by simp [affineValue]; linarith only [h]
    simp [zero] at pos

theorem cellConvex (n : ℕ) (p : Point) : Convex ℝ (sameCell n p) := by
  rintro x ⟨ix,sx⟩ y ⟨iy,sy⟩ a b ha hb hab
  constructor
  · have box : Convex ℝ (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1) :=
      (convex_Ioo _ _).prod (convex_Ioo _ _)
    have hz := box ⟨⟨ix.1,ix.2.1⟩,ix.2.2⟩ ⟨⟨iy.1,iy.2.1⟩,iy.2.2⟩ ha hb hab
    exact ⟨hz.1.1,hz.1.2,hz.2⟩
  · intro u v f
    rw [affineMix _ _ _ _ _ _ _ hab,mul_add,mul_left_comm _ a,mul_left_comm _ b]
    rcases eq_or_lt_of_le ha with h|h
    · subst a
      simpa [show b=1 by linarith] using sy u v f
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sx u v f)) (mul_nonneg hb (sy u v f).le)

theorem componentEq {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    connectedComponentIn (openRegions n) p = sameCell n p := by
  have base : p ∈ sameCell n p := ⟨hp.1,fun u v f => mul_self_pos.mpr (miss hp u v f)⟩
  apply Set.Subset.antisymm _ ((cellConvex n p).isPreconnected.subset_connectedComponentIn base (cellSubset n p))
  intro z hz
  have hreg := connectedComponentIn_subset _ _ hz
  refine ⟨hreg.1,?_⟩
  intro u v f
  have hn (w : Point) (hw : w ∈ openRegions n) := mul_ne_zero (miss hp u v f) (miss hw u v f)
  have cont : Continuous (fun w => affineValue u v f p * affineValue u v f w) := by
    cases f <;> simp [affineValue] <;> fun_prop
  exact lt_of_le_of_ne (CrossDrawing.positiveOnClosure hp cont hn (base.2 u v f) (subset_closure hz)) (hn z hreg).symm

end CrossCells

namespace CrossCells
open CrossWitness (affineValue affineMix)

def closedCell (n : ℕ) (p : Point) : Set Point := {z |
  z ∈ Set.Icc (0,0) (1,1) ∧
  ∀ u v : Endpoint n, ∀ f : Bool, 0 ≤ affineValue u v f p * affineValue u v f z}

theorem closureEq {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    closure (connectedComponentIn (openRegions n) p) = closedCell n p := by
  rw [componentEq hp]
  apply Set.Subset.antisymm
  · intro z hz
    constructor
    · apply closure_minimal (t := Set.Icc (0,0) (1,1)) _ isClosed_Icc hz
      intro x hx
      exact ⟨⟨hx.1.1.le,hx.1.2.2.1.le⟩,hx.1.2.1.le,hx.1.2.2.2.le⟩
    · intro u v f
      have cont : Continuous (fun w => affineValue u v f p * affineValue u v f w) := by
        cases f <;> simp [affineValue] <;> fun_prop
      exact closure_minimal (fun x hx => (hx.2 u v f).le :
        sameCell n p ⊆ {w | 0 ≤ affineValue u v f p * affineValue u v f w})
        (isClosed_le continuous_const cont) hz
  · rintro y ⟨iy,sy⟩
    apply closure_mono (s := openSegment ℝ p y) _ (segment_subset_closure_openSegment (right_mem_segment ..))
    rintro z ⟨a,b,ha,hb,hab,rfl⟩
    obtain ⟨⟨yl,yb⟩,yr,yt⟩ := iy
    obtain ⟨px,pr,py,pt⟩ := hp.1
    constructor
    · change 0<a*p.1+b*y.1 ∧ a*p.1+b*y.1<1 ∧ 0<a*p.2+b*y.2 ∧ a*p.2+b*y.2<1
      change 0 ≤ y.1 at yl
      change 0 ≤ y.2 at yb
      change y.1 ≤ 1 at yr
      change y.2 ≤ 1 at yt
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [mul_pos ha px,mul_pos ha py,
        mul_lt_mul_of_pos_left pr ha,mul_lt_mul_of_pos_left pt ha,
        mul_nonneg hb.le yl,mul_nonneg hb.le yb,mul_le_mul_of_nonneg_left yr hb.le,
        mul_le_mul_of_nonneg_left yt hb.le]
    · intro u v f
      rw [affineMix _ _ _ _ _ _ _ hab,mul_add,mul_left_comm _ a,mul_left_comm _ b]
      exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_self_pos.mpr (miss hp u v f))) (mul_nonneg hb.le (sy u v f))

end CrossCells

end

section

open OMA.S_oeis_a337641
namespace CrossCombined
open CrossChart CrossMidline CrossCells
open CrossWitness (affineValue)

theorem swapOpen {n : ℕ} {p : Point} (hp : p ∈ openRegions n) : p.swap ∈ openRegions n := by
  have box := hp.1
  have inside : 0 < p.swap.1 ∧ p.swap.1 < 1 ∧ 0 < p.swap.2 ∧ p.swap.2 < 1 :=
    ⟨box.2.2.1,box.2.2.2,box.1,box.2.1⟩
  refine ⟨inside,?_⟩
  intro hd
  obtain ⟨u,v,hu,hv,h|h⟩ := CrossSegments.drawingCut hd inside
  · exact CrossDrawing.avoidHorizontal hp u v hu hv h
  · exact CrossDrawing.avoidVertical hp u v hu hv h

def familySigns (n : ℕ) (p z : Point) := ∀ u v : ℤ,
  -(n:ℤ) ≤ u → u ≤ (n:ℤ)+1 → -(n:ℤ) ≤ v → v ≤ (n:ℤ)+1 →
  (height p.1 u v < p.2 ↔ height z.1 u v < z.2)

theorem componentSigns {n : ℕ} {p z : Point} (hp : p ∈ openRegions n) (hz : z ∈ openRegions n) :
    z ∈ connectedComponentIn (openRegions n) p ↔ familySigns n p z ∧ familySigns n p.swap z.swap := by
  rw [componentEq hp]
  have sign (u v : Endpoint n) (f : Bool) :
      0 < affineValue u v f p * affineValue u v f z ↔
      (0 < affineValue u v f p ↔ 0 < affineValue u v f z) := by
    have pn := miss hp u v f
    have zn := miss hz u v f
    rw [mul_pos_iff]
    grind
  have ht (u v : ℤ) (w : Point) :
      (0 < affineValue u v false w ↔ height w.1 u v < w.2) ∧
      (0 < affineValue u v true w ↔ height w.swap.1 u v < w.swap.2) := by
    simp [affineValue,height]
    constructor <;> constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    constructor <;> intro u v ul ur vl vr
    all_goals
      let a : Endpoint n := ⟨u,by exact_mod_cast And.intro ul ur⟩
      let b : Endpoint n := ⟨v,by exact_mod_cast And.intro vl vr⟩
    · exact (ht u v p).1.symm.trans (((sign a b false).mp (h.2 a b false)).trans (ht u v z).1)
    · exact (ht u v p).2.symm.trans (((sign a b true).mp (h.2 a b true)).trans (ht u v z).2)
  · rintro ⟨h,g⟩
    refine ⟨hz.1,?_⟩
    intro u v f
    have hu : -(n:ℤ) ≤ u.val ∧ u.val ≤ (n:ℤ)+1 := by exact_mod_cast u.property
    have hv : -(n:ℤ) ≤ v.val ∧ v.val ≤ (n:ℤ)+1 := by exact_mod_cast v.property
    apply (sign u v f).mpr
    cases f
    · exact (ht _ _ p).1.trans ((h _ _ hu.1 hu.2 hv.1 hv.2).trans (ht _ _ z).1.symm)
    · exact (ht _ _ p).2.trans ((g _ _ hu.1 hu.2 hv.1 hv.2).trans (ht _ _ z).2.symm)

end CrossCombined

namespace CrossCombined
open CrossChart CrossMidline

def fourAt {n : ℕ} (p z : Point) (a b c d : indices n) : Prop :=
  height z.1 (labels p a) (-a.val) < z.2 ∧ height z.1 (labels p b) (-b.val) < z.2 ∧
  z.2 < height z.1 (labels p c+1) (-c.val) ∧ z.2 < height z.1 (labels p d+1) (-d.val)

theorem stripAvoids {n : ℕ} {p z : Point} (zh : z.1<1/2)
    (strip : ∀ k ∈ indices n, height z.1 (labels p k) (-k) < z.2 ∧
      z.2 < height z.1 (labels p k+1) (-k))
    (u v : ℤ) (hv : -(n:ℝ) ≤ v ∧ (v:ℝ) ≤ n+1) : z.2 ≠ height z.1 u v := by
  have h : -(n:ℤ) ≤ v ∧ v ≤ (n:ℤ)+1 := by exact_mod_cast hv
  obtain ⟨l,r⟩ := strip (-v) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  simp only [neg_neg] at l r
  intro eq
  rw [eq] at l r
  have mon (i j : ℤ) (le : i ≤ j) : height z.1 i v ≤ height z.1 j v := by
    unfold height
    gcongr
    · linarith

  rcases le_or_gt u (labels p (-v)) with lo|hi
  · exact (not_lt_of_ge (mon _ _ lo)) l
  · exact (not_lt_of_ge (mon _ _ (by omega : labels p (-v)+1 ≤ u))) r

theorem eightCuts {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (px : p.1<1/2) (py : p.2<1/2) :
    ∃ a b c d e f g h : indices n, ∀ z : Point,
      0<z.1 → z.1<1/2 → 0<z.2 → z.2<1/2 →
      (z ∈ connectedComponentIn (openRegions n) p ↔
        fourAt p z a b c d ∧ fourAt p.swap z.swap e f g h) := by
  obtain ⟨a,b,c,d,H⟩ := regionFourLines hp px
  obtain ⟨e,f,g,h,V⟩ := regionFourLines (swapOpen hp) py
  refine ⟨a,b,c,d,e,f,g,h,?_⟩
  intro z xl xr yl yr
  change _ ↔ _ ∧ _
  unfold fourAt
  rw [← H _ _ xl xr, ← V z.swap.1 z.swap.2 yl yr]
  constructor
  · intro mem
    have hz := connectedComponentIn_subset _ _ mem
    obtain ⟨sh,sv⟩ := (componentSigns hp hz).mp mem
    constructor
    · exact fun k hk => (labelStrip hz xr hk).mp ((labelsSeparate hp hz px xr).mpr sh k hk)
    · exact fun k hk => (labelStrip (swapOpen hz) yr hk).mp
        ((labelsSeparate (swapOpen hp) (swapOpen hz) py yr).mpr sv k hk)
  · rintro ⟨sh,sv⟩
    have box : 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 := ⟨xl,by linarith,yl,by linarith⟩
    have hz : z ∈ openRegions n := by
      refine ⟨box,?_⟩
      intro hd
      obtain ⟨u,v,_,hv,t|t⟩ := CrossSegments.drawingCut hd box
      · exact stripAvoids xr sh u v hv t
      · exact stripAvoids (z := z.swap) yr sv u v hv t
    apply (componentSigns hp hz).mpr
    exact ⟨(labelsSeparate hp hz px xr).mp (fun k hk => (labelStrip hz xr hk).mpr (sh k hk)),
      (labelsSeparate (swapOpen hp) (swapOpen hz) py yr).mp
        (fun k hk => (labelStrip (swapOpen hz) yr hk).mpr (sv k hk))⟩

end CrossCombined

namespace CrossCombined
open CrossMidline

theorem midlineFamily {n : ℕ} {p z : Point} (px : p.1=1/2)
    (py : 0<p.2 ∧ p.2<1/2) (zx : 0≤z.1 ∧ z.1≤1)
    (miss : ∀ u v : ℤ, -(n:ℤ) ≤ u → u ≤ (n:ℤ)+1 → -(n:ℤ) ≤ v → v ≤ (n:ℤ)+1 →
      z.2 ≠ height z.1 u v) :
    familySigns n p z ↔ 2*n*|z.1-1/2| < z.2 ∧ z.2 < 1/2-(2*n+1)*|z.1-1/2| := by
  have pivot (u v : ℤ) : height p.1 u v < p.2 ↔ u+v ≤ 0 := by
    rw [px]
    unfold height
    constructor
    · intro h
      by_contra! bad
      have hi : (1:ℤ) ≤ u+v := by omega
      rify at hi
      linarith [py.2]
    · intro h
      rify at h
      linarith [py.1]
  constructor
  · intro same
    have low (u v : ℤ) (ul : -(n:ℤ) ≤ u) (ur : u ≤ (n:ℤ)+1)
        (vl : -(n:ℤ) ≤ v) (vr : v ≤ (n:ℤ)+1) (sum : u+v=0) :=
      (same u v ul ur vl vr).mp ((pivot u v).mpr sum.le)
    have high (u v : ℤ) (ul : -(n:ℤ) ≤ u) (ur : u ≤ (n:ℤ)+1)
        (vl : -(n:ℤ) ≤ v) (vr : v ≤ (n:ℤ)+1) (sum : u+v=1) :
        z.2 < height z.1 u v := by
      apply lt_of_le_of_ne _ (miss u v ul ur vl vr)
      by_contra! h
      have := (pivot u v).mp ((same u v ul ur vl vr).mpr h)
      omega
    rcases le_total (1/2) z.1 with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have l := low (-n) n (by omega) (by omega) (by omega) (by omega) (by omega)
      have r := high (n+1) (-n) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold height at l r
      push_cast at l r
      constructor <;> linarith only [l,r]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have l := low n (-n) (by omega) (by omega) (by omega) (by omega) (by omega)
      have r := high (-n) (n+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold height at l r
      push_cast at l r
      constructor <;> linarith only [l,r]
  · rintro ⟨l,r⟩ u v ul ur vl vr
    rw [pivot]
    obtain ⟨lo,hi⟩ := envelopes zx ul vl
    constructor
    · intro h
      exact lt_of_le_of_lt (lo h) l
    · intro h
      by_contra! bad
      exact (not_lt_of_ge (hi (by omega))) (h.trans r)

end CrossCombined

namespace CrossCombined
open CrossChart CrossMidline

theorem midlineComponent {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (px : p.1=1/2) (py : p.2<1/2) :
    ∃ a b c d : indices n, ∀ z : Point, 0<z.1 → z.1<1 →
    (z ∈ connectedComponentIn (openRegions n) p ↔
      (2*n*|z.1-1/2| < z.2 ∧ z.2 < 1/2-(2*n+1)*|z.1-1/2|) ∧
      fourAt p.swap z.swap a b c d) := by
  obtain ⟨a,b,c,d,cuts⟩ := regionFourLines (swapOpen hp) py
  refine ⟨a,b,c,d,?_⟩
  intro z xl xr
  have box := And.intro xl.le xr.le
  have low : 0 ≤ 2*(n:ℝ)*|z.1-1/2| := by positivity
  have high : 0 ≤ (2*(n:ℝ)+1)*|z.1-1/2| := by positivity
  have equiv (hz : z ∈ openRegions n) := midlineFamily (n := n) px ⟨hp.1.2.2.1,py⟩ box
    (fun u v ul ur vl vr => CrossDrawing.avoidVertical hz u v
      (by exact_mod_cast And.intro ul ur) (by exact_mod_cast And.intro vl vr))
  constructor
  · intro h
    have hz := connectedComponentIn_subset _ _ h
    obtain ⟨v,s⟩ := (componentSigns hp hz).mp h
    have bounds := (equiv hz).mp v
    have zy : z.2<1/2 := by linarith [bounds.2]
    refine ⟨bounds,(cuts z.2 z.1 hz.1.2.2.1 zy).mp ?_⟩
    exact fun k hk => (labelStrip (swapOpen hz) zy hk).mp
      ((labelsSeparate (swapOpen hp) (swapOpen hz) py zy).mpr s k hk)
  · rintro ⟨⟨l,r⟩,four⟩
    have yl : 0<z.2 := low.trans_lt l
    have yr : z.2<1/2 := by linarith
    have sh := (cuts z.2 z.1 yl yr).mpr four
    have inside : 0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1 := ⟨xl,xr,yl,by linarith⟩
    have hz : z ∈ openRegions n := by
      refine ⟨inside,?_⟩
      intro hd
      obtain ⟨u,v,hu,hv,t|t⟩ := CrossSegments.drawingCut hd inside
      · have ul : -(n:ℤ) ≤ u := by exact_mod_cast hu.1
        have vl : -(n:ℤ) ≤ v := by exact_mod_cast hv.1
        obtain ⟨lo,hi⟩ := envelopes box ul vl
        change z.2 = height z.1 u v at t
        by_cases h : u+v ≤ 0
        · linarith only [lo h,t,l]
        · linarith only [hi (by omega),t,r]
      · exact stripAvoids (z := z.swap) yr sh u v hv t
    exact (componentSigns hp hz).mpr ⟨(equiv hz).mpr ⟨l,r⟩,
      (labelsSeparate (swapOpen hp) (swapOpen hz) py yr).mp
        (fun k hk => (labelStrip (swapOpen hz) yr hk).mpr (sh k hk))⟩

end CrossCombined

namespace CrossCombined
open CrossChart

theorem midlineGlobal {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (px : p.1=1/2) (py : p.2<1/2) :
    ∃ a b c d : indices n, ∀ z : Point,
    (z ∈ connectedComponentIn (openRegions n) p ↔
      (2*n*(z.1-1/2) < z.2 ∧ -(2*n)*(z.1-1/2) < z.2 ∧
       z.2 < 1/2-(2*n+1)*(z.1-1/2) ∧ z.2 < 1/2+(2*n+1)*(z.1-1/2)) ∧
      fourAt p.swap z.swap a b c d) := by
  obtain ⟨a,b,c,d,mem⟩ := midlineComponent hp px py
  refine ⟨a,b,c,d,?_⟩
  intro z
  have non : 0 ≤ (2*(n:ℝ)) := by positivity
  have eq :
      (2*n*|z.1-1/2| < z.2 ∧ z.2 < 1/2-(2*n+1)*|z.1-1/2|) ↔
      (2*n*(z.1-1/2) < z.2 ∧ -(2*n)*(z.1-1/2) < z.2 ∧
       z.2 < 1/2-(2*n+1)*(z.1-1/2) ∧ z.2 < 1/2+(2*n+1)*(z.1-1/2)) := by
    rcases le_total 0 (z.1-1/2) with h|h
    · rw [abs_of_nonneg h]
      have m := mul_nonneg non h
      constructor
      · rintro ⟨l,r⟩
        refine ⟨l,?_,r,?_⟩ <;> linarith only [l,r,m,h]
      · exact fun t => ⟨t.1,t.2.2.1⟩
    · rw [abs_of_nonpos h]
      have m := mul_nonpos_of_nonneg_of_nonpos non h
      constructor
      · rintro ⟨l,r⟩
        refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,r,m,h]
      · rintro ⟨_,l,_,r⟩
        constructor <;> linarith only [l,r]
  rw [← eq]
  constructor
  · intro h
    have hz := connectedComponentIn_subset _ _ h
    exact (mem z hz.1.1 hz.1.2.1).mp h
  · intro h
    have m := mul_nonneg non (abs_nonneg (z.1-1/2))
    have small : |z.1-1/2| < 1/2 := by linarith only [m,h.1.1,h.1.2]
    rw [abs_lt] at small
    exact (mem z (by linarith [small.1]) (by linarith [small.2])).mpr h

end CrossCombined

namespace CrossCombined
open CrossMidline CrossCells
open CrossWitness (affineValue)

theorem leftFacesIncompatible {n : ℕ} (hn : 1 ≤ n) {p l u : Point} (hp : p ∈ openRegions n)
    (hl : l ∈ closure (connectedComponentIn (openRegions n) p))
    (hu : u ∈ closure (connectedComponentIn (openRegions n) p))
    (lb : l.2 = -(2*(n:ℝ))*(l.1-1/2)) (ltop : l.2 < 1/2+(2*n+1)*(l.1-1/2))
    (ut : u.2 = 1/2+(2*n+1)*(u.1-1/2)) (ubot : -(2*(n:ℝ))*(u.1-1/2) < u.2) : False := by
  rw [closureEq hp] at hl hu
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  let a : Endpoint n := ⟨0,by norm_num; linarith⟩
  let b : Endpoint n := ⟨2,by constructor <;> norm_num <;> linarith⟩
  have h₁ := hl.2 a b true
  have h₂ := hu.2 a b true
  have hnz := miss hp a b true
  have pos := (leftFacesSeparated hn).1 lb ltop
  have neg := (leftFacesSeparated hn).2 ut ubot
  simp [a,b,affineValue] at h₁ h₂ hnz
  rcases lt_or_gt_of_ne hnz with h|h
  · nlinarith only [mul_neg_of_neg_of_pos h (show -2*l.2+l.1>0 by linarith),h₁]
  · nlinarith only [mul_neg_of_pos_of_neg h (show -2*u.2+u.1<0 by linarith),h₂]

end CrossCombined

end

section

open OMA.S_oeis_a337641
namespace CrossDomain
open Set CrossChart CrossCombined CrossCells CrossDigital CrossMidline

def quarter : Set Point := Ioo (0:ℝ) (1/2) ×ˢ Ioo (0:ℝ) (1/2)

theorem openQuarter : IsOpen quarter := isOpen_Ioo.prod isOpen_Ioo

theorem closedQuarter : closure quarter = Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2) := by
  simp [quarter,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2)]

theorem extendQuarter {P : Set Point} (op : IsOpen P) (conn : IsPreconnected P)
    (start : (P ∩ quarter).Nonempty)
    (vertical : ∀ x ∈ ({0,1/2} : Set ℝ), ∀ y ∈ Ioo (0:ℝ) (1/2), (x,y) ∉ P)
    (horizontal : ∀ y ∈ ({0,1/2} : Set ℝ), ∀ x ∈ Ioo (0:ℝ) (1/2), (x,y) ∉ P) :
    P ⊆ quarter := by
  apply conn.subset_of_closure_inter_subset openQuarter start
  rintro ⟨x,y⟩ ⟨hc,mem⟩
  rw [closedQuarter] at hc
  have vert (e : x ∈ ({0,1/2} : Set ℝ)) : False := by
    have sub : Ioo (0:ℝ) (1/2) ⊆ (fun t : ℝ => (x,t)) ⁻¹' Pᶜ := fun t ht => vertical x e t ht
    have h := closure_minimal sub (op.isClosed_compl.preimage (by fun_prop))
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2)] at h
    exact h hc.2 mem
  have hor (e : y ∈ ({0,1/2} : Set ℝ)) : False := by
    have sub : Ioo (0:ℝ) (1/2) ⊆ (fun t : ℝ => (t,y)) ⁻¹' Pᶜ := fun t ht => horizontal y e t ht
    have h := closure_minimal sub (op.isClosed_compl.preimage (by fun_prop))
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2)] at h
    exact h hc.1 mem
  have ⟨⟨xl,xr⟩,yl,yr⟩ := hc
  exact ⟨⟨lt_of_le_of_ne xl (fun e => vert (Or.inl e.symm)),lt_of_le_of_ne xr (fun e => vert (Or.inr e))⟩,
    lt_of_le_of_ne yl (fun e => hor (Or.inl e.symm)),lt_of_le_of_ne yr (fun e => hor (Or.inr e))⟩

theorem closureChart {P C : Set Point} (op : IsOpen P) (sub : P ∩ quarter ⊆ C)
    {w : Point} (hw : w ∈ closure quarter) (wp : w ∈ P) : w ∈ closure C := by
  apply mem_closure_iff.mpr
  intro U uo uw
  obtain ⟨z,⟨zu,zp⟩,zq⟩ := mem_closure_iff.mp hw (U ∩ P) (uo.inter op) ⟨uw,wp⟩
  exact ⟨z,zu,sub ⟨zp,zq⟩⟩

theorem regularInClosure {n : ℕ} {p z : Point} (hp : p ∈ openRegions n) (hz : z ∈ openRegions n)
    (hc : z ∈ closure (connectedComponentIn (openRegions n) p)) :
    z ∈ connectedComponentIn (openRegions n) p := by
  rw [closureEq hp] at hc
  rw [componentEq hp]
  exact ⟨hz.1,fun u v b => lt_of_le_of_ne (hc.2 u v b)
    (mul_ne_zero (miss hp u v b) (miss hz u v b)).symm⟩

theorem stripPositive {n : ℕ} {p z : Point} (hp : p ∈ openRegions n) (px : p.1<1/2)
    (zx : z.1<1/2)
    (strip : ∀ k ∈ indices n, height z.1 (labels p k) (-k) < z.2 ∧
      z.2 < height z.1 (labels p k+1) (-k)) : 0 < z.2 := by
  have h := (strip 0 (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).1
  have non : 0 ≤ labels p 0 := by
    apply Int.floor_nonneg.mpr
    simp [ordinate]
    exact div_nonneg hp.1.2.2.1.le (by linarith)
  simp only [height,neg_zero,Int.cast_zero,mul_zero,add_zero] at h
  exact lt_of_le_of_lt (mul_nonneg (by linarith) (by exact_mod_cast non)) h

end CrossDomain

end

section

namespace CrossCount

theorem incidentBound {α β : Type*} (V : Set α) (E : Finset β) (onLine : α → β → Prop)
    [∀ v e, Decidable (onLine v e)]
    (vertex : ∀ v ∈ V, 2 ≤ (E.bipartiteAbove onLine v).card)
    (edge : ∀ F : Finset α, (F : Set α) ⊆ V →
        ∀ e ∈ E, (F.bipartiteBelow onLine e).card ≤ 2) :
    V.encard ≤ (E.card : ℕ∞) := by
  classical
  by_contra! big
  have succ : ((E.card+1 : ℕ):ℕ∞) ≤ V.encard := by
    simpa using (Order.add_one_le_iff_of_not_isMax (show ¬ IsMax (E.card : ℕ∞) by simp)).mpr big
  obtain ⟨S,sub,eq⟩ := Set.exists_subset_encard_eq succ
  have fin : S.Finite := Set.finite_of_encard_le_coe eq.le
  let F := fin.toFinset
  have fs : (F : Set α) = S := fin.coe_toFinset
  have sz : F.card=E.card+1 := by
    exact_mod_cast (show (F.card:ℕ∞)=((E.card+1:ℕ):ℕ∞) by
      rw [← Set.encard_coe_eq_coe_finsetCard,fs,eq])
  have fv : (F : Set α) ⊆ V := fs ▸ sub
  have cnt := Finset.card_mul_le_card_mul onLine (fun v hv => vertex v (fv hv)) (edge F fv)
  omega

end CrossCount

namespace CrossCount

theorem lineCorners {S : Set (ℝ × ℝ)} (F : Finset (ℝ × ℝ))
    (ext : ∀ z ∈ F, z ∈ S.extremePoints ℝ) (m c : ℝ)
    (line : ∀ z ∈ F, z.2=m*z.1+c) : F.card ≤ 2 := by
  classical
  by_cases empty : F.Nonempty
  · obtain ⟨l,hl,low⟩ := F.exists_min_image Prod.fst empty
    obtain ⟨r,hr,high⟩ := F.exists_max_image Prod.fst empty
    have sub : F ⊆ {l,r} := by
      intro z hz
      have zl := low z hz
      have zr := high z hz
      rcases eq_or_lt_of_le zl with e|e
      · have : z=l := Prod.ext e.symm (by rw [line z hz,line l hl,e])
        simp [this]
      rcases eq_or_lt_of_le zr with t|t
      · have : z=r := Prod.ext t (by rw [line z hz,line r hr,t])
        simp [this]
      have den : 0<r.1-l.1 := by linarith
      let a := (r.1-z.1)/(r.1-l.1)
      let b := (z.1-l.1)/(r.1-l.1)
      have hab : a+b=1 := by dsimp [a,b]; field_simp [den.ne']; ring
      have hx : a*l.1+b*r.1=z.1 := by dsimp [a,b]; field_simp [den.ne']; ring
      have seg : z ∈ openSegment ℝ l r := by
        refine ⟨a,b,div_pos (sub_pos.mpr t) den,div_pos (sub_pos.mpr e) den,hab,?_⟩
        apply Prod.ext
        · exact hx
        · change a*l.2+b*r.2=z.2
          rw [line l hl,line r hr,line z hz]
          nlinarith only [congrArg (fun v : ℝ => m*v) hx,congrArg (fun v : ℝ => c*v) hab]
      have same := (mem_extremePoints_iff_left.mp (ext z hz)).2 l
        (mem_extremePoints_iff_left.mp (ext l hl)).1 r (mem_extremePoints_iff_left.mp (ext r hr)).1 seg
      exact False.elim (e.ne (congrArg Prod.fst same))
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le .. |>.trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

end CrossCount

namespace CrossCount

def poly {ι : Type*} (f : ι → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    Set (ℝ × ℝ) := {z | ∀ i, c i ≤ f i z}

theorem noTangent {ι : Type*} [Fintype ι] (f : ι → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    {z v : ℝ × ℝ} (hz : z ∈ (poly f c).extremePoints ℝ)
    (tan : ∀ i, f i z = c i → f i v = 0) : v=0 := by
  have base := (mem_extremePoints_iff_left.mp hz).1
  let U (i : ι) := {t : ℝ | f i z = c i ∨ c i < f i z+t*f i v}
  have op (i : ι) : IsOpen (U i) := by
    by_cases e : f i z = c i
    · simp [U,e]
    · simpa [U,e] using (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const)) :
        IsOpen {t : ℝ | c i < f i z+t*f i v})
  have zero : (0:ℝ) ∈ ⋂ i, U i := by
    apply Set.mem_iInter.mpr
    intro i
    rcases eq_or_lt_of_le (base i) with h|h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa using h)
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp (isOpen_iInter_of_finite op) 0 zero
  have move (t : ℝ) (ht : |t|<ε) : z+t • v ∈ poly f c := by
    intro i
    have h := Set.mem_iInter.mp (ball (show t ∈ Metric.ball (0:ℝ) ε by simpa [Real.dist_eq] using ht)) i
    simp only [map_add,map_smul,smul_eq_mul]
    rcases h with e|e
    · rw [tan i e,e]; simp
    · exact e.le
  let t := ε/2
  have tp : 0<t := by dsimp [t]; linarith
  have ht : |t|<ε := by rw [abs_of_pos tp]; dsimp [t]; linarith
  have seg : z ∈ openSegment ℝ (z+t • v) (z+(-t) • v) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have e := (mem_extremePoints_iff_left.mp hz).2 _ (move t ht) _ (move (-t) (by simpa using ht)) seg
  exact (smul_eq_zero.mp (show t • v = 0 by simpa using congrArg (fun w => w-z) e)).resolve_left tp.ne'

end CrossCount


namespace CrossCount

theorem twoActive {ι : Type*} [Fintype ι] (f : ι → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ (poly f c).extremePoints ℝ) :
    ∃ i j, i≠j ∧ f i z=c i ∧ f j z=c j := by
  classical
  have active : ∃ i, f i z=c i := by
    by_contra! none
    have eq := noTangent f c (v := (1,0)) hz (fun i hi => (none i hi).elim)
    have := congrArg Prod.fst eq
    norm_num at this
  obtain ⟨i,hi⟩ := active
  by_contra fail
  have only (j : ι) (hj : f j z=c j) : i=j := by
    by_contra ne
    exact fail ⟨i,j,ne,hi,hj⟩
  have trivial : LinearMap.ker (f i) = ⊥ := by
    apply bot_unique
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    exact noTangent f c hz (fun j hj => (only j hj) ▸ (LinearMap.mem_ker.mp hv))
  have dim := (f i).finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp trivial)
  simp [Module.finrank_prod] at dim

end CrossCount

namespace CrossCount

theorem transposedLineCorners {S : Set (ℝ × ℝ)} (F : Finset (ℝ × ℝ))
    (ext : ∀ z ∈ F, z ∈ S.extremePoints ℝ) (m c : ℝ)
    (line : ∀ z ∈ F, z.1=m*z.2+c) : F.card ≤ 2 := by
  classical
  let e := LinearEquiv.prodComm ℝ ℝ ℝ
  let G := F.map e.toEmbedding
  have card : G.card=F.card := Finset.card_map _
  rw [← card]
  refine lineCorners (S := e '' S) G ?_ m c ?_
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    rw [← image_extremePoints e S]
    exact ⟨v,ext v hv,rfl⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    exact line v hv

theorem polygonBound {ι : Type*} [Fintype ι] (f : ι → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (lines : ∀ i, ∃ m k : ℝ,
      (∀ z, f i z=c i → z.2=m*z.1+k) ∨ (∀ z, f i z=c i → z.1=m*z.2+k)) :
    ((poly f c).extremePoints ℝ).encard ≤ (Fintype.card ι : ℕ∞) := by
  classical
  let onL (z : ℝ × ℝ) (i : ι) := f i z=c i
  apply incidentBound _ Finset.univ onL
  · intro z hz
    obtain ⟨i,j,ne,hi,hj⟩ := twoActive f c hz
    have sub : ({i,j} : Finset ι) ⊆ Finset.univ.bipartiteAbove onL z := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> simp [Finset.bipartiteAbove,onL,hi,hj]
    simpa [ne] using Finset.card_le_card sub
  · intro F fv i _
    obtain ⟨m,k,h|h⟩ := lines i
    · refine lineCorners (S := poly f c) _ ?_ m k ?_
      · intro z hz
        exact fv (Finset.mem_filter.mp hz).1
      · intro z hz
        exact h z (Finset.mem_filter.mp hz).2
    · refine transposedLineCorners (S := poly f c) _ ?_ m k ?_
      · intro z hz
        exact fv (Finset.mem_filter.mp hz).1
      · intro z hz
        exact h z (Finset.mem_filter.mp hz).2

end CrossCount

end

section

namespace CrossContainment

/-- A point moving farther vertically than horizontally on each side of
the tip supplies both signs of displacement for any shallow cut. -/
theorem tipStrict {x y x₁ y₁ x₂ y₂ m c : ℝ} (shallow : |m| ≤ 1)
    (up : |x₁-x| < y₁-y) (down : |x₂-x| < y-y₂)
    :
    (m*x₁+c ≤ y₁ ∧ m*x₂+c ≤ y₂ → m*x+c < y) ∧
    (y₁ ≤ m*x₁+c ∧ y₂ ≤ m*x₂+c → y < m*x+c) := by
  have bound (w : ℝ) : |m*(w-x)| ≤ |w-x| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right shallow (abs_nonneg (w-x))
  have hi := (abs_le.mp (bound x₁)).2
  have lo := (abs_le.mp (bound x₂)).1
  constructor
  · intro h
    linarith only [h.2,down,lo]
  · intro h
    linarith only [h.1,up,hi]

theorem steepWitness {x y t slope : ℝ} (ht : 0<t) (steep : 1 < abs slope) :
    |(x+t)-x| < |(y+slope*t)-y| ∧ |(x-t)-x| < |(y-slope*t)-y| := by
  have h := mul_lt_mul_of_pos_right steep ht
  simp [abs_mul,abs_of_pos ht] at *
  simpa [abs_mul,abs_of_pos ht] using h

end CrossContainment



namespace CrossContainment

theorem activeFaceWitness {ι : Type*} (f : ι → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (i : ι) (p q : ℝ × ℝ) (interior : ∀ j, c j < f j p)
    (outside : f i q < c i) (others : ∀ j, j≠i → c j ≤ f j q) :
    ∃ z ∈ openSegment ℝ p q, f i z=c i ∧ ∀ j, j≠i → c j < f j z := by
  let a := (c i-f i q)/(f i p-f i q)
  let b := (f i p-c i)/(f i p-f i q)
  have den : 0<f i p-f i q := by linarith [interior i]
  have ha : 0<a := div_pos (sub_pos.mpr outside) den
  have hb : 0<b := div_pos (sub_pos.mpr (interior i)) den
  have hab : a+b=1 := by dsimp [a,b]; field_simp [den.ne']; ring
  refine ⟨a • p + b • q,⟨a,b,ha,hb,hab,rfl⟩,?_,?_⟩
  · simp [a,b,smul_eq_mul]
    field_simp [den.ne']
    ring
  · intro j hj
    simp only [map_add,map_smul,smul_eq_mul]
    nlinarith only [mul_lt_mul_of_pos_left (interior j) ha,mul_le_mul_of_nonneg_left (others j hj) hb.le,
      congrArg (fun x : ℝ => x*c j) hab]

end CrossContainment

end

section

namespace CrossOctagon
open CrossCount

theorem allFaces (f : Fin 8 → (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : Fin 8 → ℝ)
    (lines : ∀ i, ∃ m k : ℝ,
      (∀ z, f i z=c i → z.2=m*z.1+k) ∨ (∀ z, f i z=c i → z.1=m*z.2+k))
    (p : ℝ × ℝ) (hp : ∀ j, c j<f j p) (large : 7<((poly f c).extremePoints ℝ).encard)
    (i : Fin 8) : ∃ z, f i z=c i ∧ ∀ j, j≠i → c j<f j z := by
  classical
  let R := Finset.univ.erase i
  let g (j : R) := f j.val
  let b (j : R) := c j.val
  have bound := polygonBound g b (fun j => lines j.val)
  have card : Fintype.card R = 7 := by simp [R,Finset.card_erase_of_mem]
  have witness : ∃ q ∈ poly g b, f i q<c i := by
    by_contra! no
    have eq : poly g b = poly f c := by
      ext q
      constructor
      · intro h j
        by_cases e : j=i
        · exact e ▸ no q h
        · exact h ⟨j,Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩⟩
      · exact fun h j => h j.val
    rw [eq,card] at bound
    exact (not_le_of_gt large) (by exact_mod_cast bound)
  obtain ⟨q,hq,bad⟩ := witness
  obtain ⟨z,_,hit,strict⟩ := CrossContainment.activeFaceWitness f c i p q hp bad
    (fun j hj => hq ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩)
  exact ⟨z,hit,strict⟩

end CrossOctagon

end

section

open OMA.S_oeis_a337641
namespace CrossSideBound
open CrossDrawing CrossCount

theorem chamberClosure {ι : Type*} (f : ι → Point →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (p : Point) (hp : ∀ i, c i < f i p) :
    closure (chamber f c) = poly f c := by
  ext y
  constructor
  · intro hy i
    exact closure_minimal (t := {z | c i ≤ f i z})
      (fun z hz => (Set.mem_iInter.mp hz i : c i < f i z).le)
      (isClosed_le continuous_const (f i).continuous_of_finiteDimensional) hy
  · intro hy
    apply closure_mono (s := openSegment ℝ p y) _ (segment_subset_closure_openSegment (right_mem_segment ..))
    rintro z ⟨a,b,ha,hb,hab,rfl⟩
    apply Set.mem_iInter.mpr
    intro i
    change c i < f i (a • p + b • y)
    simp only [map_add,map_smul,smul_eq_mul]
    nlinarith only [mul_lt_mul_of_pos_left (hp i) ha,mul_le_mul_of_nonneg_left (hy i) hb.le,
      congrArg (fun x : ℝ => x*c i) hab]

theorem sideBoundOfIncompatible {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (f : Fin 8 → Point →ₗ[ℝ] ℝ) (c : Fin 8 → ℝ)
    (lines : ∀ i, ∃ m k : ℝ,
      (∀ z, f i z=c i → z.2=m*z.1+k) ∨ (∀ z, f i z=c i → z.1=m*z.2+k))
    (region : connectedComponentIn (openRegions n) p = chamber f c)
    (i j : Fin 8)
    (excluded : ∀ x y : Point, x ∈ closure (connectedComponentIn (openRegions n) p) → y ∈ closure (connectedComponentIn (openRegions n) p) →
      (f i x=c i ∧ ∀ t, t≠i → c t<f t x) →
      (f j y=c j ∧ ∀ t, t≠j → c t<f t y) → False) :
    sideCount n p ≤ 7 := by
  have base := mem_connectedComponentIn hp
  rw [region] at base
  have ins : ∀ t, c t < f t p := Set.mem_iInter.mp base
  have cl := congrArg closure region |>.trans (chamberClosure f c p ins)
  by_contra! large
  change 7 < ((closure (connectedComponentIn (openRegions n) p)).extremePoints ℝ).encard at large
  rw [cl] at large
  have face := CrossOctagon.allFaces f c lines p ins large
  obtain ⟨x,hx,sx⟩ := face i
  obtain ⟨y,hy,sy⟩ := face j
  have incl (k : Fin 8) (z : Point) (hit : f k z=c k)
      (strict : ∀ t, t≠k → c t<f t z) : z ∈ closure (connectedComponentIn (openRegions n) p) := by
    rw [cl]
    intro t
    by_cases h : t=k
    · simpa [h,hit]
    · exact (strict t h).le
  exact excluded x y (incl i x hx sx) (incl j y hy sy) ⟨hx,sx⟩ ⟨hy,sy⟩

end CrossSideBound

end

section

open OMA.S_oeis_a337641
namespace CrossMidlineBound
open CrossChart CrossCombined CrossDrawing CrossSideBound

def lin (a b : ℝ) : Point →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem lin_apply (a b : ℝ) (z : Point) : lin a b z = a*z.1+b*z.2 := rfl

theorem bound {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (px : p.1=1/2) (py : p.2<1/2) : sideCount n p ≤ 7 := by
  obtain ⟨a,b,c,d,mem⟩ := midlineGlobal hp px py
  let A : ℝ := labels p.swap a
  let B : ℝ := labels p.swap b
  let C : ℝ := (labels p.swap c : ℝ)+1
  let D : ℝ := (labels p.swap d : ℝ)+1
  let f : Fin 8 → Point →ₗ[ℝ] ℝ := ![lin (-(2*n)) 1,lin (2*n) 1,
    lin (-(2*n+1)) (-1),lin (2*n+1) (-1),
    lin 1 (A+a.val),lin 1 (B+b.val),lin (-1) (-C-c.val),lin (-1) (-D-d.val)]
  let k : Fin 8 → ℝ := ![-(n:ℝ),n,-(n:ℝ)-1,n,A,B,-C,-D]
  refine sideBoundOfIncompatible hp f k ?_ ?_ 1 3 ?_
  · intro i
    fin_cases i
    · refine ⟨(2*n : ℝ),(-n : ℝ),Or.inl ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-(2*n) : ℝ),(n : ℝ),Or.inl ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-(2*n+1) : ℝ),(n+1 : ℝ),Or.inl ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(2*n+1 : ℝ),(-n : ℝ),Or.inl ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-A-a.val : ℝ),(A : ℝ),Or.inr ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-B-b.val : ℝ),(B : ℝ),Or.inr ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-C-c.val : ℝ),(C : ℝ),Or.inr ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
    · refine ⟨(-D-d.val : ℝ),(D : ℝ),Or.inr ?_⟩
      intro z h
      simp [f,k,Matrix.cons_val] at h
      linarith only [h]
  · ext z
    rw [mem]
    simp [chamber,Fin.forall_fin_succ,f,k,fourAt,CrossMidline.height,A,B,C,D,Matrix.cons_val]
    constructor <;> intro h <;> rcases h with ⟨h1,h2⟩ <;> grind <;> linarith
  · intro x y hx hy sx sy
    have t := sx.2 3 (by decide)
    have u := sy.2 1 (by decide)
    have l := sx.1
    have r := sy.1
    simp [f,k,Matrix.cons_val] at t u l r
    apply leftFacesIncompatible hn hp hx hy <;> linarith only [t,u,l,r]

end CrossMidlineBound

end

section

open OMA.S_oeis_a337641
namespace CrossSymmetry
open CrossCells CrossCombined
open CrossWitness (affineValue)

theorem swapClosed {n : ℕ} {p z : Point} (h : z ∈ closedCell n p) :
    z.swap ∈ closedCell n p.swap := by
  obtain ⟨⟨xl,yl⟩,xr,yr⟩ := h.1
  refine ⟨⟨⟨yl,xl⟩,yr,xr⟩,?_⟩
  intro u v f
  cases f
  · exact h.2 u v true
  · exact h.2 u v false

theorem swapSideCount {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    sideCount n p.swap = sideCount n p := by
  let e := LinearEquiv.prodComm ℝ ℝ ℝ
  have cells : closedCell n p.swap = e '' closedCell n p := by
    ext z
    constructor
    · intro h
      exact ⟨z.swap,swapClosed h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact swapClosed h
  unfold sideCount
  rw [closureEq (swapOpen hp),closureEq hp,cells,← image_extremePoints e]
  exact e.injective.encard_image _

theorem horizontalMidline {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (py : p.2=1/2) (px : p.1<1/2) : sideCount n p ≤ 7 := by
  rw [← swapSideCount hp]
  exact CrossMidlineBound.bound hn (swapOpen hp) py px

end CrossSymmetry

end

section

open OMA.S_oeis_a337641
namespace CrossReflect
open CrossCells
open CrossWitness (affineValue)

/-- Reflection in the horizontal midline of the drawing. -/
noncomputable def reflect : Point ≃ᵃ[ℝ] Point :=
  (AffineEquiv.refl ℝ ℝ).prodCongr (AffineEquiv.constVSub ℝ (1 : ℝ))

@[simp] theorem reflect_apply (p : Point) : reflect p = (p.1, 1 - p.2) := rfl

@[simp] theorem reflect_twice (p : Point) : reflect (reflect p) = p := by
  simp [reflect_apply]

private def complement {n : ℕ} (i : Endpoint n) : Endpoint n := ⟨1-i.val, by
  push_cast
  constructor <;> linarith [i.property.1,i.property.2]⟩

private theorem reflectVertical {n : ℕ} (u v : Endpoint n) (p : Point) :
    affineValue u v false (reflect p) =
      -affineValue (complement u) (complement v) false p := by
  simp [affineValue,complement]
  ring

private theorem reflectHorizontal {n : ℕ} (u v : Endpoint n) (p : Point) :
    affineValue u v true (reflect p) = affineValue v u true p := by
  simp [affineValue]
  ring

theorem reflectOpen {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    reflect p ∈ openRegions n := by
  apply cellSubset n (reflect p)
  constructor
  · change 0 < p.1 ∧ p.1 < 1 ∧ 0 < 1-p.2 ∧ 1-p.2 < 1
    exact ⟨hp.1.1,hp.1.2.1,by linarith [hp.1.2.2.2],by linarith [hp.1.2.2.1]⟩
  · intro u v f
    apply mul_self_pos.mpr
    cases f
    · rw [reflectVertical]
      exact neg_ne_zero.mpr (miss hp _ _ false)
    · rw [reflectHorizontal]
      exact miss hp _ _ true

theorem reflectClosed {n : ℕ} {p z : Point} (h : z ∈ closedCell n p) :
    reflect z ∈ closedCell n (reflect p) := by
  obtain ⟨⟨xl,yl⟩,xr,yr⟩ := h.1
  constructor
  · change (0 ≤ z.1 ∧ 0 ≤ 1-z.2) ∧ z.1 ≤ 1 ∧ 1-z.2 ≤ 1
    exact ⟨⟨xl,by linarith⟩,xr,by linarith⟩
  · intro u v f
    cases f
    · simpa only [reflectVertical,neg_mul_neg] using h.2 (complement u) (complement v) false
    · simpa only [reflectHorizontal] using h.2 v u true

private theorem affineExtreme (e : Point ≃ᵃ[ℝ] Point) (s : Set Point) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  have seg (x y : Point) : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment _ e.toAffineMap x y
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨⟨p,hp.1,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    rw [← seg] at h
    exact congrArg e (hp.2 hu hv (e.injective.mem_set_image.mp h))
  · intro h
    obtain ⟨p,hp,rfl⟩ := h.1
    refine ⟨p,mem_extremePoints_iff_left.mpr ⟨hp,?_⟩,rfl⟩
    intro u hu v hv hs
    apply e.injective
    apply h.2 (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)
    rw [← seg]
    exact Set.mem_image_of_mem e hs

theorem reflectSideCount {n : ℕ} {p : Point} (hp : p ∈ openRegions n) :
    sideCount n (reflect p) = sideCount n p := by
  have cells : closedCell n (reflect p) = reflect '' closedCell n p := by
    ext z
    constructor
    · intro h
      exact ⟨reflect z,by simpa only [reflect_twice] using reflectClosed h,reflect_twice z⟩
    · rintro ⟨x,h,rfl⟩
      exact reflectClosed h
  unfold sideCount
  rw [closureEq (reflectOpen hp),closureEq hp,cells,← affineExtreme]
  exact reflect.injective.encard_image _

private theorem notCenter {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    (hx : p.1 = 1/2) : p.2 ≠ 1/2 := by
  have h := CrossDrawing.avoidVertical hp 0 1
    (by push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    (by push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [hx] using h

theorem verticalMidline {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (hx : p.1 = 1/2) : sideCount n p ≤ 7 := by
  rcases lt_or_gt_of_ne (notCenter hp hx) with hy | hy
  · exact CrossMidlineBound.bound hn hp hx hy
  · rw [← reflectSideCount hp]
    apply CrossMidlineBound.bound hn (reflectOpen hp) hx
    change 1-p.2 < 1/2
    linarith

theorem eitherMidline {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (h : p.1 = 1/2 ∨ p.2 = 1/2) : sideCount n p ≤ 7 := by
  rcases h with hx | hy
  · exact verticalMidline hn hp hx
  · rw [← CrossSymmetry.swapSideCount hp]
    exact verticalMidline hn (CrossCombined.swapOpen hp) hy

end CrossReflect

end

section

open OMA.S_oeis_a337641
namespace CrossDomain
open Set CrossChart CrossCombined CrossCells CrossMidline

def strips (n : ℕ) (p z : Point) := ∀ k ∈ indices n,
  height z.1 (labels p k) (-k) < z.2 ∧ z.2 < height z.1 (labels p k+1) (-k)

theorem midlineRegular {n : ℕ} {p z : Point} (zx : z.1=1/2)
    (zy : 0<z.2 ∧ z.2<1/2) (sh : strips n p.swap z.swap) : z ∈ openRegions n := by
  have box : 0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1 := ⟨by linarith,by linarith,zy.1,by linarith [zy.2]⟩
  refine ⟨box,?_⟩
  intro hd
  obtain ⟨u,v,hu,hv,h|h⟩ := CrossSegments.drawingCut hd box
  · rw [zx] at h
    by_cases low : u+v ≤ 0
    · rify at low
      linarith [zy.1]
    · have high : 1 ≤ u+v := by omega
      rify at high
      linarith [zy.2]
  · exact stripAvoids (z := z.swap) zy.2 sh u v hv h

theorem noMidline {n : ℕ} (hn : 1 ≤ n) {p z : Point} (hz : z ∈ connectedComponentIn (openRegions n) p)
    (large : 7 < sideCount n p) : z.1 ≠ 1/2 ∧ z.2 ≠ 1/2 := by
  have eq : sideCount n p = sideCount n z := by unfold sideCount; rw [connectedComponentIn_eq hz]
  rw [eq] at large
  have no := fun h => (not_le_of_gt large) (CrossReflect.eitherMidline hn (connectedComponentIn_subset _ _ hz) h)
  exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩

theorem confined {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (pq : p ∈ quarter) (large : 7 < sideCount n p) :
    connectedComponentIn (openRegions n) p ⊆ quarter := by
  let C := connectedComponentIn (openRegions n) p
  have con : IsPreconnected C := isPreconnected_connectedComponentIn
  have half (g : Point → ℝ) (cg : Continuous g) (pg : g p < 1/2)
      (avoid : ∀ z ∈ C, g z ≠ 1/2) : C ⊆ {z | g z < 1/2} := by
    apply con.subset_of_closure_inter_subset (isOpen_lt cg continuous_const)
      ⟨p,mem_connectedComponentIn hp,pg⟩
    rintro z ⟨cl,hz⟩
    have le : g z ≤ 1/2 := closure_minimal (t := {z | g z ≤ 1/2})
      (fun x (hx : g x < 1/2) => hx.le) (isClosed_le cg continuous_const) cl
    exact lt_of_le_of_ne le (avoid z hz)
  have hx := half Prod.fst continuous_fst pq.1.2 (fun _ hz => (noMidline hn hz large).1)
  have hy := half Prod.snd continuous_snd pq.2.2 (fun _ hz => (noMidline hn hz large).2)
  intro z hz
  have reg := connectedComponentIn_subset _ _ hz
  exact ⟨⟨reg.1.1,hx hz⟩,reg.1.2.2.1,hy hz⟩

theorem globalChart {n : ℕ} (hn : 1 ≤ n) {p : Point} (hp : p ∈ openRegions n)
    (pq : p ∈ quarter) (large : 7 < sideCount n p) {P : Set Point}
    (op : IsOpen P) (con : IsPreconnected P)
    (loc : ∀ z ∈ quarter, z ∈ P ↔ z ∈ connectedComponentIn (openRegions n) p)
    (hstrip : ∀ z ∈ P, 0<z.2 → z.2<1/2 → strips n p.swap z.swap)
    (vstrip : ∀ z ∈ P, 0<z.1 → z.1<1/2 → strips n p z) :
    connectedComponentIn (openRegions n) p = P := by
  have closed (z : Point) (wp : z ∈ P) (wq : z ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2)) :
      z ∈ closure (connectedComponentIn (openRegions n) p) :=
    closureChart op (fun w hw => (loc w hw.2).mp hw.1) (closedQuarter.symm ▸ wq) wp
  have inside : P ⊆ quarter := by
    apply extendQuarter op con ⟨p,(loc p pq).mpr (mem_connectedComponentIn hp),pq⟩
    · intro x e y hy h
      obtain rfl|e := e
      · have positive := stripPositive (swapOpen hp) pq.2.2 (z := (y,0)) hy.2 (hstrip _ h hy.1 hy.2)
        exact (lt_irrefl 0) positive
      · change x=1/2 at e
        subst x
        have reg := midlineRegular (p := p) (z := (1/2,y)) rfl hy (hstrip _ h hy.1 hy.2)
        have cm := regularInClosure hp reg (closed _ h ⟨⟨by norm_num,le_rfl⟩,hy.1.le,hy.2.le⟩)
        exact (noMidline hn cm large).1 rfl
    · intro y e x hx h
      obtain rfl|e := e
      · have positive := stripPositive hp pq.1.2 (z := (x,0)) hx.2 (vstrip _ h hx.1 hx.2)
        exact (lt_irrefl 0) positive
      · change y=1/2 at e
        subst y
        have reg := midlineRegular (p := p.swap) (z := (1/2,x)) rfl hx (vstrip _ h hx.1 hx.2)
        have cm := regularInClosure hp (swapOpen reg) (closed _ h ⟨⟨hx.1.le,hx.2.le⟩,by norm_num,le_rfl⟩)
        exact (noMidline hn cm large).2 rfl
  exact Set.Subset.antisymm (fun z hz => (loc z (confined hn hp pq large hz)).mpr hz)
    (fun z hz => (loc z (inside hz)).mp hz)

end CrossDomain

namespace CrossDomain
open CrossChart CrossCombined CrossMidline Set

theorem jointStrips {n : ℕ} {p z : Point} (hp : p ∈ openRegions n)
    (pq : p ∈ quarter) (zq : z ∈ quarter) :
    z ∈ connectedComponentIn (openRegions n) p ↔ strips n p z ∧ strips n p.swap z.swap := by
  constructor
  · intro cm
    have hz := connectedComponentIn_subset _ _ cm
    obtain ⟨v,h⟩ := (componentSigns hp hz).mp cm
    exact ⟨fun k hk => (labelStrip hz zq.1.2 hk).mp ((labelsSeparate hp hz pq.1.2 zq.1.2).mpr v k hk),
      fun k hk => (labelStrip (swapOpen hz) zq.2.2 hk).mp
        ((labelsSeparate (swapOpen hp) (swapOpen hz) pq.2.2 zq.2.2).mpr h k hk)⟩
  · rintro ⟨v,h⟩
    obtain ⟨⟨xl,xr⟩,yl,yr⟩ := zq
    have box : 0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1 := ⟨xl,by linarith,yl,by linarith⟩
    have hz : z ∈ openRegions n := by
      refine ⟨box,?_⟩
      intro hd
      obtain ⟨u,w,_,hw,H|H⟩ := CrossSegments.drawingCut hd box
      · exact stripAvoids xr v u w hw H
      · exact stripAvoids (z := z.swap) yr h u w hw H
    apply (componentSigns hp hz).mpr
    exact ⟨(labelsSeparate hp hz pq.1.2 xr).mp (fun k hk => (labelStrip hz xr hk).mpr (v k hk)),
      (labelsSeparate (swapOpen hp) (swapOpen hz) pq.2.2 yr).mp
        (fun k hk => (labelStrip (swapOpen hz) yr hk).mpr (h k hk))⟩

end CrossDomain

end

section

namespace CrossPivot
open CrossDigital CrossEnvelope

def exchanges (D : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  (∃ x ∈ D, f x < g x) ∧ ∃ x ∈ D, g x < f x

def fourBounds (I : Finset ℤ) (h : ℤ → ℤ) (a b c d : I) : Prop :=
  ∀ s ∈ slopes I h, ∀ k : I,
    ordinateLine h k s ≤ max (ordinateLine h a s) (ordinateLine h b s) ∧
    min (ordinateLine h c s) (ordinateLine h d s) ≤ ordinateLine h k s

private theorem normalizePair {ι : Type*} {f : ι → ℝ → ℝ} {D : Set ℝ} {a b : ι}
    (dom : ∀ s ∈ D, ∀ k, f k s ≤ max (f a s) (f b s)) :
    ∃ a' b' : ι, (∀ s ∈ D, ∀ k, f k s ≤ max (f a' s) (f b' s)) ∧
      (a'=b' ∨ exchanges D (f a') (f b')) := by
  classical
  by_cases one : ∃ s ∈ D, f a s < f b s
  · by_cases two : ∃ s ∈ D, f b s < f a s
    · exact ⟨a,b,dom,Or.inr ⟨one,two⟩⟩
    · refine ⟨b,b,?_,Or.inl rfl⟩
      intro s hs k
      have le : f a s ≤ f b s := le_of_not_gt (fun v => two ⟨s,hs,v⟩)
      simpa [max_eq_right le] using dom s hs k
  · refine ⟨a,a,?_,Or.inl rfl⟩
    intro s hs k
    have le : f b s ≤ f a s := le_of_not_gt (fun v => one ⟨s,hs,v⟩)
    simpa [max_eq_left le] using dom s hs k

theorem chooseNormalized {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) :
    ∃ a b c d : I, fourBounds I h a b c d ∧
      (a=b ∨ exchanges (slopes I h) (ordinateLine h a) (ordinateLine h b)) ∧
      (c=d ∨ exchanges (slopes I h) (ordinateLine h c) (ordinateLine h d)) := by
  obtain ⟨a,b,low⟩ := supportsOnDomain ne block domain false
  obtain ⟨c,d,high⟩ := supportsOnDomain ne block domain true
  obtain ⟨a',b',lo,sw⟩ := normalizePair low
  obtain ⟨c',d',hi,tw⟩ := normalizePair high
  refine ⟨a',b',c',d',?_,sw,?_⟩
  · intro s hs k
    have m := hi s hs k
    change -ordinateLine h k s ≤ max (-ordinateLine h c' s) (-ordinateLine h d' s) at m
    refine ⟨lo s hs k,?_⟩
    rcases le_total (ordinateLine h c' s) (ordinateLine h d' s) with e|e
    · rw [min_eq_left e]
      rw [max_eq_left (neg_le_neg e)] at m
      exact neg_le_neg_iff.mp m
    · rw [min_eq_right e]
      rw [max_eq_right (neg_le_neg e)] at m
      exact neg_le_neg_iff.mp m
  · rcases tw with eq|⟨⟨u,hu,lt⟩,v,hv,gt⟩
    · exact Or.inl eq
    · exact Or.inr ⟨⟨v,hv,neg_lt_neg_iff.mp gt⟩,u,hu,neg_lt_neg_iff.mp lt⟩

private theorem crosses {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b : I}
    (ex : exchanges (slopes I h) (ordinateLine h a) (ordinateLine h b)) :
    ∃ s ∈ slopes I h, ordinateLine h a s = ordinateLine h b s := by
  obtain ⟨⟨x,hx,lt⟩,y,hy,gt⟩ := ex
  have co (k : I) : Continuous (ordinateLine h k) := by unfold ordinateLine; fun_prop
  exact (slopesConvex I ne h).isPreconnected.intermediate_value₂ hx hy
    (co a).continuousOn (co b).continuousOn lt.le gt.le

private theorem mkContact {I : Finset ℤ} {h : ℤ → ℤ} {s : ℝ} {a b : I}
    (neq : a ≠ b) (tie : ordinateLine h a s = ordinateLine h b s)
    (ext : (∀ k : I, ordinateLine h k s ≤ ordinateLine h a s) ∨
      (∀ k : I, ordinateLine h a s ≤ ordinateLine h k s)) : contact I h s := by
  have diff : a.val ≠ b.val := fun eq => neq (Subtype.ext eq)
  rcases lt_or_gt_of_ne diff with ord|ord
  · refine ⟨a,a.property,b,b.property,ord,tie,?_⟩
    rcases ext with e|e
    · exact Or.inl (fun k hk => e ⟨k,hk⟩)
    · exact Or.inr (fun k hk => e ⟨k,hk⟩)
  · refine ⟨b,b.property,a,a.property,ord,tie.symm,?_⟩
    rcases ext with e|e
    · exact Or.inl (fun k hk => (e ⟨k,hk⟩).trans tie.le)
    · exact Or.inr (fun k hk => tie.ge.trans (e ⟨k,hk⟩))

theorem commonContact {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b c d : I}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (cover : fourBounds I h a b c d) (ab : a≠b) (cd : c≠d)
    (low : exchanges (slopes I h) (ordinateLine h a) (ordinateLine h b))
    (high : exchanges (slopes I h) (ordinateLine h c) (ordinateLine h d)) :
    ∃ s ∈ slopes I h, ordinateLine h a s = ordinateLine h b s ∧
      ordinateLine h c s = ordinateLine h d s ∧
      ∀ k : I, ordinateLine h k s ≤ ordinateLine h a s ∧ ordinateLine h c s ≤ ordinateLine h k s := by
  obtain ⟨s,hs,sa⟩ := crosses ne low
  obtain ⟨t,ht,tc⟩ := crosses ne high
  have ml (k : I) : ordinateLine h k s ≤ ordinateLine h a s := by
    simpa [← sa] using (cover s hs k).1
  have mu (k : I) : ordinateLine h c t ≤ ordinateLine h k t := by
    simpa [← tc] using (cover t ht k).2
  have st := uniqueContact block hs ht (mkContact ab sa (Or.inl ml)) (mkContact cd tc (Or.inr mu))
  subst t
  exact ⟨s,hs,sa,tc,fun k => ⟨ml k,mu k⟩⟩

end CrossPivot

end

section

namespace CrossSlopes

theorem firstEndpointBound {n p q k u v : ℤ} (hn : 0 ≤ n) (hp : 0 < p)
    (hh : 2*p < q) (hk : 0 ≤ k ∧ k ≤ q) (hv : -n ≤ v ∧ v ≤ n+1)
    (line : (q-p)*u+p*v = k) : -n ≤ u ∧ u ≤ n+1 := by
  have d : 0 < q-p := by omega
  have margin := mul_pos (show 0 < n+1 by omega) (show 0 < q-2*p by omega)
  constructor
  · by_contra! h
    have low : u ≤ -(n+1) := by omega
    nlinarith [mul_le_mul_of_nonneg_left low d.le,mul_le_mul_of_nonneg_left hv.2 hp.le,hk.1]
  · by_contra! h
    have high : n+2 ≤ u := by omega
    nlinarith [mul_le_mul_of_nonneg_left high d.le,mul_le_mul_of_nonneg_left hv.1 hp.le,hk.2]

theorem slopeCriterion {n p q k m : ℤ} (hn : 0 ≤ n) (hp : 0 < p)
    (hh : 2*p < q) (hk : 0 ≤ k ∧ k ≤ q) :
    (∃ u v : ℤ, (-n ≤ u ∧ u ≤ n+1) ∧ (-n ≤ v ∧ v ≤ n+1) ∧
        v-u=m ∧ (q-p)*u+p*v=k) ↔
    q ∣ k-p*m ∧ -n*q ≤ k+(q-p)*m ∧ k+(q-p)*m ≤ (n+1)*q := by
  have hq : 0 < q := by omega
  constructor
  · rintro ⟨u,v,_,hv,rfl,he⟩
    refine ⟨⟨u,by linarith only [he]⟩,?_,?_⟩ <;>
      nlinarith only [he,mul_le_mul_of_nonneg_right hv.1 hq.le,mul_le_mul_of_nonneg_right hv.2 hq.le]
  · rintro ⟨⟨u,he⟩,hl,hr⟩
    have line : (q-p)*u+p*(u+m)=k := by linarith only [he]
    have eq : (u+m)*q = k+(q-p)*m := by linarith only [he]
    rw [← eq] at hl hr
    have hv := And.intro ((mul_le_mul_iff_left₀ hq).mp hl) ((mul_le_mul_iff_left₀ hq).mp hr)
    exact ⟨u,u+m,firstEndpointBound hn hp hh hk hv line,hv,by ring,line⟩

end CrossSlopes

namespace CrossSlopes

def feasible (n p q k m : ℤ) : Prop :=
  q ∣ k-p*m ∧ -n*q ≤ k+(q-p)*m ∧ k+(q-p)*m ≤ (n+1)*q

theorem endpointResiduals {n p q k a b : ℤ} (hp : 0 < p) (hh : 2*p < q)
    (ha : feasible n p q k a) (hb : feasible n p q k b)
    (left : ∀ m, feasible n p q k m → a ≤ m)
    (right : ∀ m, feasible n p q k m → m ≤ b) :
    0 ≤ k+(q-p)*a+n*q ∧ k+(q-p)*a+n*q < q*(q-p) ∧
    0 ≤ (n+1)*q-k-(q-p)*b ∧ (n+1)*q-k-(q-p)*b < q*(q-p) := by
  obtain ⟨⟨r,hr⟩,al,ar⟩ := ha
  obtain ⟨⟨s,hs⟩,bl,br⟩ := hb
  have pos : 0 < q*(q-p) := mul_pos (by omega) (by omega)
  have low : k+(q-p)*(a-q) < -n*q := by
    by_contra! h
    have := left (a-q) ⟨⟨r+p,by linarith only [hr]⟩,h,by nlinarith only [ar,pos]⟩
    omega
  have high : (n+1)*q < k+(q-p)*(b+q) := by
    by_contra! h
    have := right (b+q) ⟨⟨s-p,by linarith only [hs]⟩,by nlinarith only [bl,pos],h⟩
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [low,high,al,br]

theorem extremeErrors {n p q k a b : ℤ} (hp : 0 < p) (hh : 2*p < q)
    (ha : feasible n p q k a) (hb : feasible n p q k b)
    (left : ∀ m, feasible n p q k m → a ≤ m)
    (right : ∀ m, feasible n p q k m → m ≤ b) :
    -(q*(q-p)) < (q-p)*(a+b)-(q-2*k) ∧
    (q-p)*(a+b)-(q-2*k) < q*(q-p) := by
  obtain ⟨al,low,br,high⟩ := endpointResiduals hp hh ha hb left right
  constructor <;> linarith only [al,low,br,high]

theorem adjacentSpread {p q k a b c f : ℤ} (hd : 1 ≤ q-p)
    (h₁ : |(q-p)*(a+b)-(q-2*k)| < q*(q-p))
    (h₂ : |(q-p)*(c+f)-(q-2*(k+1))| < q*(q-p)) :
    |(c+f)-(a+b)| < 2*q+2 := by
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> by_contra! hn
  · have := mul_le_mul_of_nonneg_left hn (show 0 ≤ q-p by omega)
    nlinarith only [this,h₁.2,h₂.1,hd]
  · have := mul_le_mul_of_nonneg_left hn (show 0 ≤ q-p by omega)
    nlinarith only [this,h₁.1,h₂.2,hd]

end CrossSlopes

namespace CrossSlopes

theorem oppositeExtremes {p q k a b : ℤ} (hp : 0 < p) (hh : 2*p < q)
    (hk : 0 ≤ k ∧ k ≤ q) (width : q ≤ b-a) (ha : 2 ≤ |a|) (hb : 2 ≤ |b|)
    (err : |(q-p)*(a+b)-(q-2*k)| < q*(q-p)) : a < 0 ∧ 0 < b := by
  have hd : 0 ≤ q-p := by omega
  rw [abs_lt] at err
  have small : -(q+2) < a+b ∧ a+b < q+2 := by
    constructor <;> by_contra! bad
    · have h := mul_le_mul_of_nonneg_left bad hd
      nlinarith only [h,err.1,hh,hk.2]
    · have h := mul_le_mul_of_nonneg_left bad hd
      nlinarith only [h,err.2,hh,hk.1]
  rw [le_abs] at ha hb
  omega

theorem slopeSpacing {n p q k a b : ℤ} (cop : IsCoprime q p)
    (ha : feasible n p q k a) (hb : feasible n p q k b) :
    q ∣ b-a := by
  have d := dvd_sub ha.1 hb.1
  have h : q ∣ p*(b-a) := by rwa [show p*(b-a) = (k-p*a)-(k-p*b) by ring]
  exact cop.dvd_of_dvd_mul_left h

end CrossSlopes


namespace CrossSlopes

theorem rowWidth {n p q k a b A : ℤ} (hp : 0 < p) (hh : 2*p < q)
    (ha : feasible n p q k a) (hb : feasible n p q k b)
    (left : ∀ m, feasible n p q k m → a ≤ m)
    (right : ∀ m, feasible n p q k m → m ≤ b) (width : b-a=q*A) :
    (q-p)*A ≤ 2*n+1 ∧ 2*n+1 < (q-p)*(A+2) := by
  obtain ⟨⟨r,hr⟩,al,ar⟩ := ha
  obtain ⟨⟨s,hs⟩,bl,br⟩ := hb
  have hq : 0 < q := by omega
  have pos : 0 < q*(q-p) := mul_pos hq (by omega)
  have low : k+(q-p)*(a-q) < -n*q := by
    by_contra! h
    have := left (a-q) ⟨⟨r+p,by linarith only [hr]⟩,h,by nlinarith only [ar,pos]⟩
    omega
  have high : (n+1)*q < k+(q-p)*(b+q) := by
    by_contra! h
    have := right (b+q) ⟨⟨s-p,by linarith only [hs]⟩,by nlinarith only [bl,pos],h⟩
    omega
  have eq := congrArg (fun z : ℤ => (q-p)*z) width
  constructor
  · apply (mul_le_mul_iff_left₀ hq).mp
    nlinarith only [eq,al,br]
  · apply (mul_lt_mul_iff_left₀ hq).mp
    nlinarith only [eq,low,high]

theorem compareWidths {d W A B : ℤ} (hd : 0 < d)
    (ha : d*A ≤ W ∧ W < d*(A+2)) (hb : d*B ≤ W ∧ W < d*(B+2)) :
    |A-B| ≤ 1 := by
  have left : d*A < d*(B+2) := lt_of_le_of_lt ha.1 hb.2
  have right : d*B < d*(A+2) := lt_of_le_of_lt hb.1 ha.2
  have := (mul_lt_mul_iff_right₀ hd).mp left
  have := (mul_lt_mul_iff_right₀ hd).mp right
  rw [abs_le]
  omega

end CrossSlopes

namespace CrossSlopes

theorem adjacentDifferentResidues {n p q k a c : ℤ} (hq : 1<q)
    (ha : feasible n p q k a) (hc : feasible n p q (k+1) c) : ¬ q ∣ a-c := by
  rintro ⟨v,hv⟩
  obtain ⟨r,hr⟩ := ha.1
  obtain ⟨t,ht⟩ := hc.1
  have one : q ∣ 1 := ⟨t-r-p*v,by nlinarith only [hr,ht,congrArg (fun z : ℤ => p*z) hv]⟩
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) one
  omega

/-- Directed endpoint rounding at two neighboring rows. The residuals
each occupy one half-open interval of length q*d. -/
theorem adjacentEndpointBound {a c q d L R : ℤ} (hd : 0<d)
    (spacing : ¬ q ∣ a-c)
    (bounds : 0 ≤ L ∧ L < q*d ∧ 0 ≤ R ∧ R < q*d)
    (shift : L-R=d*(a-c)-1 ∨ L-R=1-d*(a-c)) : |a-c| ≤ q-1 := by
  have notPlus : a-c≠q := by intro e; exact spacing (e ▸ dvd_refl q)
  have notMinus : a-c≠ -q := by intro e; exact spacing (e ▸ (show q ∣ -q from ⟨-1, by ring⟩))
  have left : -(q+1)<a-c := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad hd.le
    rcases shift with h|h <;> nlinarith only [this,h,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,hd]
  have right : a-c<q+1 := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad hd.le
    rcases shift with h|h <;> nlinarith only [this,h,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,hd]
  rw [abs_le]
  omega

end CrossSlopes

namespace CrossSlopes

theorem adjacentEndpoints {n p q k a b c f : ℤ} (hp : 0 < p) (hh : 2*p < q)
    (ha : feasible n p q k a) (hb : feasible n p q k b)
    (hc : feasible n p q (k+1) c) (hf : feasible n p q (k+1) f)
    (la : ∀ m, feasible n p q k m → a ≤ m)
    (rb : ∀ m, feasible n p q k m → m ≤ b)
    (lc : ∀ m, feasible n p q (k+1) m → c ≤ m)
    (rf : ∀ m, feasible n p q (k+1) m → m ≤ f) :
    |a-c| ≤ q-1 ∧ |b-f| ≤ q-1 := by
  obtain ⟨al,au,bl,bu⟩ := endpointResiduals hp hh ha hb la rb
  obtain ⟨cl,cu,fl,fu⟩ := endpointResiduals hp hh hc hf lc rf
  constructor
  · exact adjacentEndpointBound (by omega : 0 < q-p)
      (adjacentDifferentResidues (by omega) ha hc) ⟨al,au,cl,cu⟩ (Or.inl (by ring))
  · exact adjacentEndpointBound (by omega : 0 < q-p)
      (adjacentDifferentResidues (by omega) hb hf) ⟨bl,bu,fl,fu⟩ (Or.inr (by ring))

end CrossSlopes

end

section

namespace CrossPivot
open CrossDigital CrossEnvelope

/-- Parameters are in the physical chart, so the pivot abscissa is p/q. -/
structure Rows (I : Finset ℤ) (h : ℤ → ℤ) (a b c d : I) (p q k : ℤ) : Prop where
  positive : 0 < p
  half : 2*p < q
  coprime : IsCoprime q p
  domain : (p:ℝ)/((q:ℝ)-p) ∈ slopes I h
  strip : ∀ i ∈ I, k+1-(q-p) ≤ (q-p)*h i-p*i ∧ (q-p)*h i-p*i ≤ k
  lowerA : (q-p)*h a-p*a.val=k
  lowerB : (q-p)*h b-p*b.val=k
  upperC : (q-p)*(h c+1)-p*c.val=k+1
  upperD : (q-p)*(h d+1)-p*d.val=k+1

private theorem rationalAtTie {I : Finset ℤ} {h : ℤ → ℤ} {a b : I} {s : ℝ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (neq : a≠b) (range : s∈Set.Ioo (0:ℝ) 1)
    (tie : ordinateLine h a s=ordinateLine h b s) :
    ∃ p B start : ℤ, IsCoprime p B ∧ 1<B ∧ s=(p:ℝ)/B ∧
      ∀ i, start ≤ i → i<start+B → i∈I := by
  have gen (i j : I) (ord : i.val<j.val) (eq : ordinateLine h i s=ordinateLine h j s) :
      ∃ p B start : ℤ, IsCoprime p B ∧ 1<B ∧ s=(p:ℝ)/B ∧
        ∀ w, start ≤ w → w<start+B → w∈I := by
    obtain ⟨p,B,cop,hB,dist,rat⟩ := reducedTie h ord range eq
    exact ⟨p,B,i,cop,hB,rat,fun w wl wr => block i i.property j j.property w wl (by omega)⟩
  rcases lt_or_gt_of_ne (show a.val≠b.val from fun e => neq (Subtype.ext e)) with ab|ba
  · exact gen a b ab tie
  · exact gen b a ba tie.symm

theorem rowsOfExchange {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b c d : I}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (cover : fourBounds I h a b c d) (ab : a≠b) (cd : c≠d)
    (low : exchanges (slopes I h) (ordinateLine h a) (ordinateLine h b))
    (high : exchanges (slopes I h) (ordinateLine h c) (ordinateLine h d)) :
    ∃ p q k, Rows I h a b c d p q k := by
  obtain ⟨s,hs,sa,sc,ext⟩ := commonContact ne block cover ab cd low high
  obtain ⟨p,B,start,cop,hB,es,bk⟩ := rationalAtTie block ab hs.1 sa
  obtain ⟨range,t,inside⟩ := hs
  subst s
  have pos : 0 < (B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have lowp : 0 < p := by exact_mod_cast ((div_pos_iff_of_pos_right pos).mp range.1)
  have upp : p < B := by exact_mod_cast ((div_lt_one pos).mp range.2)
  let k : ℤ := ⌊t*B⌋
  have bounds (i : ℤ) (hi : i∈I) : k+1-B ≤ B*h i-p*i ∧ B*h i-p*i ≤ k := by
    obtain ⟨lo,up⟩ := inside i hi
    field_simp [pos] at lo up
    have l : (k:ℝ) < ((B*h i-p*i+B : ℤ):ℝ) := by
      push_cast
      linarith only [Int.floor_le (t*B),up]
    have u : B*h i-p*i ≤ ⌊t*B⌋ := by apply Int.le_floor.mpr; push_cast; linarith only [lo]
    have l' : k < B*h i-p*i+B := by exact_mod_cast l
    omega
  have all := fullResidueStrip cop (by omega : 0 < B) bk bounds
  obtain ⟨i,hi,im⟩ := all k (by omega) le_rfl
  obtain ⟨j,hj,jm⟩ := all (k+1-B) le_rfl (by omega)
  have expand (i : ℤ) : ((B*h i-p*i : ℤ):ℝ)=ordinateLine h i ((p:ℝ)/B)*B := by
    unfold ordinateLine
    push_cast
    field_simp [pos.ne']
  have compare (i j : ℤ) (le : ordinateLine h i ((p:ℝ)/B) ≤ ordinateLine h j ((p:ℝ)/B)) :
      B*h i-p*i ≤ B*h j-p*j := by
    have he := mul_le_mul_of_nonneg_right le pos.le
    rw [← expand,← expand] at he
    exact_mod_cast he
  have atA := compare i a (ext ⟨i,hi⟩).1
  have atC := compare c j (ext ⟨j,hj⟩).2
  have atB := compare a b sa.le
  have atD := compare d c sc.ge
  have lowA : B*h a-p*a.val=k := by have := bounds a a.property; omega
  have lowB : B*h b-p*b.val=k := by have := bounds b b.property; omega
  have upC : B*h c-p*c.val=k+1-B := by have := bounds c c.property; omega
  have upD : B*h d-p*d.val=k+1-B := by have := bounds d d.property; omega
  refine ⟨p,p+B,k,lowp,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨u,v,eq⟩ := cop
    exact ⟨v,u-v,by linarith only [eq]⟩
  · simpa using (show (p:ℝ)/B ∈ slopes I h from ⟨range,t,inside⟩)
  · simpa only [add_sub_cancel_left] using bounds
  · simpa only [add_sub_cancel_left] using lowA
  · simpa only [add_sub_cancel_left] using lowB
  · simp only [add_sub_cancel_left]
    linarith only [upC]
  · simp only [add_sub_cancel_left]
    linarith only [upD]

theorem chartPivot {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    (block : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I)
    (domain : (slopes I h).Nonempty) :
    ∃ a b c d : I, fourBounds I h a b c d ∧
      (a≠b → c≠d → ∃ p q k, Rows I h a b c d p q k) := by
  obtain ⟨a,b,c,d,cover,low,high⟩ := chooseNormalized ne block domain
  exact ⟨a,b,c,d,cover,fun ab cd => rowsOfExchange ne block cover ab cd
    (low.resolve_left ab) (high.resolve_left cd)⟩

end CrossPivot

end

section

open OMA.S_oeis_a337641
namespace CrossDomain
open Set CrossChart CrossMidline CrossPivot

theorem axisLabels {n : ℕ} {p : Point} {C : Set Point} {t : ℝ}
    (ct : (0,t) ∈ closure C) (ht : 0<t ∧ t<1)
    (sh : ∀ z ∈ C, strips n p z) : ∀ i ∈ indices n, labels p i=0 := by
  intro i hi
  have lo (z : Point) (hz : z ∈ C) := (sh z hz i hi).1
  have up (z : Point) (hz : z ∈ C) := (sh z hz i hi).2
  have l := closure_minimal (t := {z : Point | height z.1 (labels p i) (-i) ≤ z.2})
    (fun z hz => (lo z hz).le) (isClosed_le (by unfold height; fun_prop) continuous_snd) ct
  have u := closure_minimal (t := {z : Point | z.2 ≤ height z.1 (labels p i+1) (-i)})
    (fun z hz => (up z hz).le) (isClosed_le continuous_snd (by unfold height; fun_prop)) ct
  change height 0 _ _ ≤ t at l
  change t ≤ height 0 _ _ at u
  simp [height] at l u
  have high : (labels p i:ℝ)<1 := lt_of_le_of_lt l ht.2
  have low : (0:ℝ)<(labels p i:ℝ)+1 := lt_of_lt_of_le ht.1 u
  have high' : labels p i<1 := by exact_mod_cast high
  have low' : 0<labels p i+1 := by exact_mod_cast low
  omega

theorem rowsExcludeAxis {n : ℕ} {p : Point} {a b c d : indices n} {P Q K : ℤ}
    (ab : a ≠ b) (rows : Rows (indices n) (labels p) a b c d P Q K)
    {C : Set Point} (sh : ∀ z ∈ C, strips n p z) {t : ℝ} (ht : 0<t ∧ t<1) :
    (0,t) ∉ closure C := by
  intro ct
  have zero := axisLabels ct ht sh
  have la := rows.lowerA
  have lb := rows.lowerB
  rw [zero _ a.property] at la
  rw [zero _ b.property] at lb
  apply ab
  apply Subtype.ext
  apply mul_left_cancel₀ rows.positive.ne'
  linarith only [la,lb]

end CrossDomain

end

section

open OMA.S_oeis_a337641
namespace CrossFour
open Set CrossCount CrossDrawing CrossMidlineBound CrossSideBound

structure Four where
  slope : Fin 4 → ℤ
  intercept : Fin 4 → ℤ

namespace Four
def line (F : Four) (i : Fin 4) (x : ℝ) : ℝ := F.slope i*x+F.intercept i
def gap (F : Four) (i : Fin 4) (z : Point) : ℝ :=
  if i.val<2 then z.2-F.line i z.1 else F.line i z.1-z.2
def inside (F : Four) (z : Point) := ∀ i, 0<F.gap i z
def face (F : Four) (i : Fin 4) (z : Point) := F.gap i z=0 ∧ ∀ j,j≠i → 0<F.gap j z

def coeff (F : Four) (i : Fin 4) (swap : Bool) : Point →ₗ[ℝ] ℝ :=
  let m : ℝ := F.slope i
  if i.val<2 then (if swap then lin 1 (-m) else lin (-m) 1)
  else (if swap then lin (-1) m else lin m (-1))
def const (F : Four) (i : Fin 4) : ℝ := if i.val<2 then F.intercept i else -(F.intercept i : ℝ)
theorem coeff_gap (F : Four) (i : Fin 4) (sw : Bool) (z : Point) :
    F.coeff i sw z-F.const i=F.gap i (if sw then z.swap else z) := by
  cases sw <;> by_cases h : i.val<2 <;> simp [coeff,const,gap,line,h] <;> ring

theorem line_of_zero (F : Four) (i : Fin 4) (z : Point) :
    F.gap i z = 0 ↔ z.2 = F.line i z.1 := by
  unfold gap
  split_ifs <;> constructor <;> intro h <;> linarith

theorem insideOpen (F : Four) : IsOpen {z | F.inside z} := by
  change IsOpen {z : Point | ∀ i, 0<F.gap i z}
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt continuous_const
  unfold gap
  split_ifs <;> unfold line <;> fun_prop

end Four

def region (V H : Four) := {z : Point | V.inside z ∧ H.inside z.swap}

noncomputable def idx : Fin 8 ≃ (Fin 4 ⊕ Fin 4) := (@finSumFinEquiv 4 4).symm

noncomputable def coeff (V H : Four) (i : Fin 8) := (idx i).elim (fun j => V.coeff j false) (fun j => H.coeff j true)
noncomputable def const (V H : Four) (i : Fin 8) := (idx i).elim V.const H.const

theorem toChamber (V H : Four) : region V H = chamber (coeff V H) (const V H) := by
  ext z
  simp only [region,mem_setOf_eq,chamber,mem_iInter]
  constructor
  · rintro ⟨v,h⟩ i
    change const V H i < coeff V H i z
    unfold const coeff
    cases t : idx i with
    | inl j => exact sub_pos.mp ((V.coeff_gap j false z).symm ▸ v j)
    | inr j => exact sub_pos.mp ((H.coeff_gap j true z).symm ▸ h j)
  · intro all
    constructor
    · intro j
      have val := all (idx.symm (Sum.inl j))
      change const V H _ < coeff V H _ z at val
      simp [const,coeff] at val
      exact (V.coeff_gap j false z) ▸ sub_pos.mpr val
    · intro j
      have val := all (idx.symm (Sum.inr j))
      change const V H _ < coeff V H _ z at val
      simp [const,coeff] at val
      exact (H.coeff_gap j true z) ▸ sub_pos.mpr val

theorem fullFaces {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (large : 7<sideCount n p)
    (V H : Four) (eq : connectedComponentIn (openRegions n) p = region V H) :
    (∀ i, ∃ z : Point, V.face i z ∧ H.inside z.swap) ∧
    (∀ i, ∃ z : Point, H.face i z.swap ∧ V.inside z) := by
  rw [toChamber] at eq
  have base := mem_connectedComponentIn hp
  rw [eq] at base
  have ins := mem_iInter.mp base
  change 7 < ((closure (connectedComponentIn (openRegions n) p)).extremePoints ℝ).encard at large
  rw [eq,chamberClosure _ _ p ins] at large
  have faces := CrossOctagon.allFaces (coeff V H) (const V H) (by
    intro i
    unfold coeff const
    cases h : idx i with
    | inl j =>
      refine ⟨V.slope j,V.intercept j,Or.inl ?_⟩
      intro z e
      exact (V.line_of_zero j z).mp ((V.coeff_gap j false z) ▸ sub_eq_zero.mpr e)
    | inr j =>
      refine ⟨H.slope j,H.intercept j,Or.inr ?_⟩
      intro z e
      exact (H.line_of_zero j z.swap).mp ((H.coeff_gap j true z) ▸ sub_eq_zero.mpr e)) p ins large
  constructor
  · intro j
    obtain ⟨z,hit,s⟩ := faces (idx.symm (Sum.inl j))
    simp [coeff,const] at hit
    refine ⟨z,⟨(V.coeff_gap j false z) ▸ sub_eq_zero.mpr hit,?_⟩,?_⟩
    · intro i ne
      have t := s (idx.symm (.inl i)) (by simpa using ne)
      simp [coeff,const] at t
      exact (V.coeff_gap i false z) ▸ sub_pos.mpr t
    · intro i
      have t := s (idx.symm (.inr i)) (by simp)
      simp [coeff,const] at t
      exact (H.coeff_gap i true z) ▸ sub_pos.mpr t
  · intro j
    obtain ⟨z,hit,s⟩ := faces (idx.symm (Sum.inr j))
    simp [coeff,const] at hit
    refine ⟨z,⟨(H.coeff_gap j true z) ▸ sub_eq_zero.mpr hit,?_⟩,?_⟩
    · intro i ne
      have t := s (idx.symm (.inr i)) (by simpa using ne)
      simp [coeff,const] at t
      exact (H.coeff_gap i true z) ▸ sub_pos.mpr t
    · intro i
      have t := s (idx.symm (.inl i)) (by simp)
      simp [coeff,const] at t
      exact (V.coeff_gap i false z) ▸ sub_pos.mpr t

end CrossFour

namespace CrossFour
open Set CrossCount CrossDrawing CrossSideBound
theorem faceClosure (V H : Four) {p z : Point} (pin : p ∈ region V H)
    (wv : ∀ i, 0≤V.gap i z) (wh : ∀ i, 0≤H.gap i z.swap) : z ∈ closure (region V H) := by
  rw [toChamber] at pin ⊢
  rw [chamberClosure (coeff V H) (const V H) p (mem_iInter.mp pin)]
  intro i
  unfold coeff const
  cases e : idx i with
  | inl j => exact sub_nonneg.mp ((V.coeff_gap j false z).symm ▸ wv j)
  | inr j => exact sub_nonneg.mp ((H.coeff_gap j true z).symm ▸ wh j)

theorem Four.faceWeak {F : Four} {i : Fin 4} {z : Point} (h : F.face i z) :
    ∀ j, 0≤F.gap j z := by
  intro j
  by_cases eq : j=i
  · simp [eq,h.1]
  · exact (h.2 j eq).le

theorem regionOpen (V H : Four) : IsOpen (region V H) :=
  V.insideOpen.inter (H.insideOpen.preimage continuous_swap)

theorem regionConnected (V H : Four) : IsPreconnected (region V H) := by
  rw [toChamber]
  exact (chamberConvex _ _).isPreconnected

end CrossFour

end

section

open OMA.S_oeis_a337641
namespace CrossFour
open Set CrossDomain CrossPivot CrossChart

theorem noAxisInside {n : ℕ} {p : Point} {a b c d : indices n} {P Q K : ℤ}
    (ab : a ≠ b) (rows : Rows (indices n) (labels p) a b c d P Q K)
    (F : Four) (cuts : ∀ z : Point, 0<z.1 → z.1<1/2 → F.inside z → strips n p z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : ¬F.inside (0,t) := by
  let S : Set Point := {z | F.inside z} ∩ quarter
  have sub : Ioo (0:ℝ) (1/2) ⊆ (fun t : ℝ => (0,t)) ⁻¹' {z | F.inside z}ᶜ := by
    intro u hu face
    have ct : (0,u) ∈ closure S := closureChart F.insideOpen (fun _ h => h)
      (closedQuarter.symm ▸ (show (0,u) ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2) from
        ⟨⟨le_rfl,by norm_num⟩,hu.1.le,hu.2.le⟩)) face
    exact rowsExcludeAxis ab rows (C := S) (fun z hz => cuts z hz.2.1.1 hz.2.1.2 hz.1)
      ⟨hu.1,by linarith [hu.2]⟩ ct
  have cl := closure_minimal sub (F.insideOpen.isClosed_compl.preimage (by fun_prop))
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2)] at cl
  exact cl ht

theorem slopeNonzero (F : Four) {i : Fin 4} {z : Point} (hit : F.face i z)
    (coord : z.2 ∈ Icc (0:ℝ) (1/2)) (ne : z.2 ≠ 0) : F.slope i ≠ 0 := by
  intro zero
  have e := (F.line_of_zero i z).mp hit.1
  simp [Four.line,zero] at e
  have l : 0 < (F.intercept i : ℝ) := by rw [← e]; exact lt_of_le_of_ne coord.1 ne.symm
  have r : (F.intercept i : ℝ)<1 := by rw [← e]; linarith [coord.2]
  have l' : 0 < F.intercept i := by exact_mod_cast l
  have r' : F.intercept i < 1 := by exact_mod_cast r
  omega

theorem activeSlopes {n : ℕ} {p : Point} (hp : p ∈ openRegions n)
    {V H : Four} (eq : connectedComponentIn (openRegions n) p = region V H)
    (small : region V H ⊆ quarter) (large : 7<sideCount n p)
    (vexclude : ∀ x ∈ Icc (0:ℝ) (1/2), ¬V.inside (0,x))
    (hexclude : ∀ x ∈ Icc (0:ℝ) (1/2), ¬H.inside (0,x)) :
    (∀ i, V.slope i≠0) ∧ (∀ i, H.slope i≠0) := by
  obtain ⟨vf,hf⟩ := fullFaces hp large V H eq
  have pin : p ∈ region V H := eq ▸ mem_connectedComponentIn hp
  have bounds {z : Point} (v : ∀ i, 0≤V.gap i z) (h : ∀ i, 0≤H.gap i z.swap) :
      z ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2) :=
    closedQuarter ▸ closure_mono small (faceClosure V H pin v h)
  constructor
  · intro i
    obtain ⟨z,v,h⟩ := vf i
    have box := bounds (Four.faceWeak v) (fun j => (h j).le)
    apply slopeNonzero V v box.2
    intro zero
    exact hexclude z.1 box.1 (by simpa [Prod.swap,zero] using h)
  · intro i
    obtain ⟨z,h,v⟩ := hf i
    have box := bounds (fun j => (v j).le) (Four.faceWeak h)
    apply slopeNonzero H h box.1
    intro zero
    exact vexclude z.2 box.2 (by convert v using 1; exact Prod.ext zero.symm rfl)

end CrossFour

end

section

open OMA.S_oeis_a337641
namespace CrossRaw
open CrossChart CrossCombined CrossDomain CrossFour CrossMidline CrossPivot

structure Chart (n : ℕ) (p : Point) where
  a : indices n
  b : indices n
  c : indices n
  d : indices n
  cuts : ∀ z : Point, 0<z.1 → z.1<1/2 → (strips n p z ↔ fourAt p z a b c d)
  cover : fourBounds (indices n) (labels p) a b c d
  pivot : a≠b → c≠d → ∃ u v k, Rows (indices n) (labels p) a b c d u v k

namespace Chart
variable {n : ℕ} {p : Point}

noncomputable def asFour (G : Chart n p) : Four where
  slope := ![-G.a.val-labels p G.a,-G.b.val-labels p G.b,
    -G.c.val-(labels p G.c+1),-G.d.val-(labels p G.d+1)]
  intercept := ![labels p G.a,labels p G.b,labels p G.c+1,labels p G.d+1]

theorem asFourCuts (G : Chart n p) (z : Point) :
    G.asFour.inside z ↔ fourAt p z G.a G.b G.c G.d := by
  simp [Four.inside,Four.gap,Four.line,asFour,Fin.forall_fin_succ,fourAt,height]
  constructor <;> rintro ⟨la,lb,lc,ld⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [la,lb,lc,ld]

theorem distinct (G : Chart n p) (faces : ∀ i, ∃ z, G.asFour.face i z) :
    G.a≠G.b ∧ G.c≠G.d := by
  constructor
  · intro eq
    obtain ⟨z,hit,s⟩ := faces 0
    have pos := s 1 (by decide)
    simp [asFour,Four.gap,Four.line,eq] at pos hit
    linarith
  · intro eq
    obtain ⟨z,hit,s⟩ := faces 2
    have pos := s 3 (by decide)
    simp [asFour,Four.gap,Four.line,eq] at pos hit
    linarith

theorem stripEquiv (G : Chart n p) (z : Point) (xl : 0<z.1) (xr : z.1<1/2) :
    strips n p z ↔ G.asFour.inside z := (G.cuts z xl xr).trans (G.asFourCuts z).symm

end Chart

theorem quarterRegion {n : ℕ} {p : Point} (hn : 1 ≤ n) (hp : p ∈ openRegions n)
    (pq : p ∈ quarter) (large : 7<sideCount n p) (V : Chart n p) (H : Chart n p.swap) :
    connectedComponentIn (openRegions n) p = region V.asFour H.asFour := by
  apply globalChart hn hp pq large (regionOpen _ _) (regionConnected _ _)
  · intro z zq
    rw [jointStrips hp pq zq,V.stripEquiv z zq.1.1 zq.1.2,H.stripEquiv z.swap zq.2.1 zq.2.2]
    rfl
  · intro z hz yl yr
    exact (H.stripEquiv z.swap yl yr).mpr hz.2
  · intro z hz xl xr
    exact (V.stripEquiv z xl xr).mpr hz.1

end CrossRaw

end

section

namespace CrossPivot
open CrossDigital CrossEnvelope CrossChart

private theorem reverseBefore {h : ℤ → ℤ} {i j : ℤ} {s t : ℝ}
    (ij : i<j) (tie : ordinateLine h i s=ordinateLine h j s) :
    (t<s → ordinateLine h i t<ordinateLine h j t) ∧
    (s<t → ordinateLine h j t<ordinateLine h i t) := by
  have cast : (i:ℝ)<j := by exact_mod_cast ij
  unfold ordinateLine at *
  constructor <;> intro st <;> nlinarith only [tie,mul_pos (sub_pos.mpr st) (sub_pos.mpr cast)]

/-- When an envelope is represented by two affine lines, each additional
line touching the same pivot has its index between their indices. -/
theorem betweenIndices {D : Set ℝ} (op : IsOpen D) {h : ℤ → ℤ} {i a b : ℤ} {s : ℝ}
    (hs : s∈D) (ta : ordinateLine h i s=ordinateLine h a s)
    (tb : ordinateLine h i s=ordinateLine h b s)
    (major : (∀ t ∈ D, ordinateLine h i t ≤ max (ordinateLine h a t) (ordinateLine h b t)) ∨
      (∀ t ∈ D, min (ordinateLine h a t) (ordinateLine h b t) ≤ ordinateLine h i t)) :
    min a b ≤ i ∧ i ≤ max a b := by
  obtain ⟨ε,ep,ball⟩ := Metric.isOpen_iff.mp op s hs
  have lm : s-ε/2∈D := ball (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have rm : s+ε/2∈D := ball (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have lt : s-ε/2<s := by linarith
  have rt : s<s+ε/2 := by linarith
  constructor <;> by_contra! bad
  · obtain ⟨ia,ib⟩ := lt_min_iff.mp bad
    rcases major with hi|lo
    · exact (not_lt_of_ge (hi _ rm)) (max_lt ((reverseBefore ia ta).2 rt) ((reverseBefore ib tb).2 rt))
    · exact (not_lt_of_ge (lo _ lm)) (lt_min ((reverseBefore ia ta).1 lt) ((reverseBefore ib tb).1 lt))
  · obtain ⟨ai,bi⟩ := max_lt_iff.mp bad
    rcases major with hi|lo
    · exact (not_lt_of_ge (hi _ lm)) (max_lt ((reverseBefore ai ta.symm).1 lt) ((reverseBefore bi tb.symm).1 lt))
    · exact (not_lt_of_ge (lo _ rm)) (lt_min ((reverseBefore ai ta.symm).2 rt) ((reverseBefore bi tb.symm).2 rt))

private theorem ofSameRow {p q i j level : ℤ} {h : ℤ → ℤ} (pos : 0 < q-p)
    (hi : (q-p)*h i-p*i=level) (hj : (q-p)*h j-p*j=level) :
    ordinateLine h i ((p:ℝ)/((q:ℝ)-p)) = ordinateLine h j ((p:ℝ)/((q:ℝ)-p)) := by
  have nz : (q:ℝ)-p ≠ 0 := by exact_mod_cast pos.ne'
  unfold ordinateLine
  field_simp [nz]
  rify at hi hj
  linarith only [hi,hj]

theorem lowerIndexRange {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b c d : I}
    {p q k : ℤ} (row : Rows I h a b c d p q k) (cover : fourBounds I h a b c d)
    {i : ℤ} (hi : i∈I) (touch : (q-p)*h i-p*i=k) :
    min a.val b.val ≤ i ∧ i ≤ max a.val b.val := by
  have pos : 0<q-p := by linarith only [row.positive,row.half]
  exact betweenIndices (slopesOpen I ne h) row.domain
    (ofSameRow pos touch row.lowerA) (ofSameRow pos touch row.lowerB)
    (Or.inl (fun t ht => (cover t ht ⟨i,hi⟩).1))

theorem upperIndexRange {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b c d : I}
    {p q k : ℤ} (row : Rows I h a b c d p q k) (cover : fourBounds I h a b c d)
    {i : ℤ} (hi : i∈I) (touch : (q-p)*(h i+1)-p*i=k+1) :
    min c.val d.val ≤ i ∧ i ≤ max c.val d.val := by
  have pos : 0<q-p := by linarith only [row.positive,row.half]
  have eq (j : ℤ) (e : (q-p)*(h j+1)-p*j=k+1) : (q-p)*h j-p*j=k+1-(q-p) := by
    linarith only [e]
  exact betweenIndices (slopesOpen I ne h) row.domain
    (ofSameRow pos (eq _ touch) (eq _ row.upperC)) (ofSameRow pos (eq _ touch) (eq _ row.upperD))
    (Or.inr (fun t ht => (cover t ht ⟨i,hi⟩).2))

theorem levelBounds {n : ℕ} {z : OMA.S_oeis_a337641.Point} (hz : z∈OMA.S_oeis_a337641.openRegions n)
    (half : z.1<1/2) {a b c d : indices n} {p q k : ℤ}
    (row : Rows (indices n) (labels z) a b c d p q k) : 0≤k ∧ k+1≤q := by
  have zb : 0<1-z.1 := by linarith
  have zl : 0 ≤ labels z 0 := by
    apply Int.le_floor.mpr
    simp only [ordinate,Int.cast_zero,mul_zero,add_zero]
    exact_mod_cast (div_pos hz.1.2.2.1 zb).le
  have zu : labels z (-1) ≤ 0 := by
    have e : labels z (-1)<1 := by
      apply Int.floor_lt.mpr
      simp only [ordinate,Int.cast_neg,Int.cast_one,mul_neg,mul_one,← sub_eq_add_neg]
      exact (div_lt_one zb).mpr (by linarith only [hz.1.2.2.2])
    omega
  have first := (row.strip 0 (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2
  have last := (row.strip (-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).1
  have pos : 0 ≤ q-p := by linarith only [row.positive,row.half]
  constructor <;> nlinarith only [first,last,mul_nonneg pos zl,mul_nonpos_of_nonneg_of_nonpos pos zu]

end CrossPivot

end

section

open OMA.S_oeis_a337641
namespace CrossPivot
open CrossDigital CrossEnvelope CrossMidline

theorem allChartCuts {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ}
    {a b c d : I} (cover : fourBounds I h a b c d) (domain : (slopes I h).Nonempty) :
    ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t : ℝ,
      (∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) ↔
      (max (ordinateLine h a s) (ordinateLine h b s) < t ∧
       t < min (ordinateLine h c s) (ordinateLine h d s)+1) := by
  let pair (i j : I) := {s : ℝ | ordinateLine h i s < ordinateLine h j s+1}
  have cv (i j : I) : Convex ℝ (pair i j) := by
    intro s hs t ht x y hx hy xy
    change ordinateLine h i s < ordinateLine h j s+1 at hs
    change ordinateLine h i t < ordinateLine h j t+1 at ht
    change ordinateLine h i (x*s+y*t) < ordinateLine h j (x*s+y*t)+1
    unfold ordinateLine at *
    rcases eq_or_lt_of_le hx with z|z
    · subst x
      simpa [show y=1 by linarith] using ht
    · nlinarith only [mul_lt_mul_of_pos_left hs z,mul_le_mul_of_nonneg_left ht.le hy,
        congrArg (fun w : ℝ => w*((h i:ℝ)-h j-1)) xy]
  let D := Set.Ioo (0:ℝ) 1 ∩ (pair a c ∩ pair a d) ∩ (pair b c ∩ pair b d)
  have conn : IsPreconnected D := (((convex_Ioo 0 1).inter ((cv a c).inter (cv a d))).inter
    ((cv b c).inter (cv b d))).isPreconnected
  have fmt (s : ℝ) : s ∈ D ↔ s ∈ Set.Ioo (0:ℝ) 1 ∧
      max (ordinateLine h a s) (ordinateLine h b s) < min (ordinateLine h c s) (ordinateLine h d s)+1 := by
    simp only [D,pair,Set.mem_inter_iff,Set.mem_ofPred_eq,← min_add_add_right,max_lt_iff,lt_min_iff]
    tauto
  have inside (s t : ℝ) (ss : s ∈ Set.Ioo (0:ℝ) 1)
      (v : ∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) : s ∈ slopes I h := by
    refine ⟨ss,t,?_⟩
    intro i hi
    have e := v i hi
    unfold ordinateLine at e
    constructor <;> linarith only [e.1,e.2]
  have selected (s t : ℝ) (v : ∀ k ∈ I, ordinateLine h k s < t ∧ t < ordinateLine h k s+1) :
      max (ordinateLine h a s) (ordinateLine h b s) < t ∧
      t < min (ordinateLine h c s) (ordinateLine h d s)+1 := by
    refine ⟨max_lt (v a a.property).1 (v b b.property).1,?_⟩
    rw [← min_add_add_right,lt_min_iff]
    exact ⟨(v c c.property).2,(v d d.property).2⟩
  have actual (s : ℝ) (ss : s∈slopes I h) : s∈D := by
    obtain ⟨y,v⟩ := ss.2
    have e := selected s y (fun i hi => by
      unfold ordinateLine
      constructor <;> linarith only [(v i hi).1,(v i hi).2])
    exact (fmt s).mpr ⟨ss.1,e.1.trans e.2⟩
  have cont (k : ℤ) : Continuous (ordinateLine h k) := by unfold ordinateLine; fun_prop
  have recover {s t : ℝ} (hs : s ∈ closure (slopes I h))
      (l : max (ordinateLine h a s) (ordinateLine h b s)<t)
      (u : t < min (ordinateLine h c s) (ordinateLine h d s)+1) :
      ∀ k ∈ I, ordinateLine h k s<t ∧ t<ordinateLine h k s+1 := by
    intro k hk
    have lower := closure_minimal (fun v hv => (cover v hv ⟨k,hk⟩).1)
      (isClosed_le (cont k) ((cont a).max (cont b))) hs
    have upper := closure_minimal (fun v hv => (cover v hv ⟨k,hk⟩).2)
      (isClosed_le ((cont c).min (cont d)) (cont k)) hs
    exact ⟨lt_of_le_of_lt lower l,lt_of_lt_of_le u (add_le_add_left upper 1)⟩
  have sub := conn.subset_of_closure_inter_subset (slopesOpen I ne h)
    ⟨domain.choose,actual _ domain.choose_spec,domain.choose_spec⟩ (by
      rintro s ⟨hs,ds⟩
      obtain ⟨ss,sz⟩ := (fmt s).mp ds
      obtain ⟨y,ly,uy⟩ := exists_between sz
      exact inside s y ss (recover hs ly uy))
  intro s ss t
  exact ⟨selected s t,fun v => recover (subset_closure (sub ((fmt s).mpr ⟨ss,v.1.trans v.2⟩))) v.1 v.2⟩

theorem physicalCuts {I : Finset ℤ} (ne : I.Nonempty) {h : ℤ → ℤ} {a b c d : I}
    (cover : fourBounds I h a b c d) (domain : (slopes I h).Nonempty) :
    ∀ x y : ℝ, 0<x → x<1/2 →
      ((∀ k ∈ I, height x (h k) (-k) < y ∧ y < height x (h k+1) (-k)) ↔
       (height x (h a) (-a.val) < y ∧ height x (h b) (-b.val) < y ∧
       y < height x (h c+1) (-c.val) ∧ y < height x (h d+1) (-d.val))) := by
  intro x y xl xr
  have den : 0 < 1-x := by linarith
  have dom : x/(1-x) ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos xl den,(div_lt_one den).mpr (by linarith)⟩
  have eq := allChartCuts ne cover domain _ dom (y/(1-x))
  rw [max_lt_iff,← min_add_add_right,lt_min_iff] at eq
  have cc (k : ℤ) := CrossChart.chartCuts h k x y (by linarith : x<1)
  constructor
  · intro v
    obtain ⟨⟨la,lb⟩,lc,ld⟩ := eq.mp (fun k hk => ⟨(cc k).1.mpr (v k hk).1,(cc k).2.mpr (v k hk).2⟩)
    exact ⟨(cc a).1.mp la,(cc b).1.mp lb,(cc c).2.mp lc,(cc d).2.mp ld⟩
  · rintro ⟨la,lb,lc,ld⟩ k hk
    have v := eq.mpr ⟨⟨(cc a).1.mpr la,(cc b).1.mpr lb⟩,(cc c).2.mpr lc,(cc d).2.mpr ld⟩ k hk
    exact ⟨(cc k).1.mp v.1,(cc k).2.mp v.2⟩

end CrossPivot

end

section

namespace CrossPivot
open CrossDigital CrossEnvelope CrossChart CrossSlopes
open OMA.S_oeis_a337641

structure ExtremalRow (n p q k lo hi : ℤ) : Prop where
  first : feasible n p q k lo
  last : feasible n p q k hi
  bounds : ∀ m, feasible n p q k m → lo ≤ m ∧ m ≤ hi

private theorem gridRow {n : ℕ} {p q l : ℤ} (hp : 0<p) (hh : 2*p<q) (level : 0≤l ∧ l≤q)
    (H : ℤ → ℤ) (a b : indices n)
    (ha : (q-p)*H a-p*a.val=l) (hb : (q-p)*H b-p*b.val=l)
    (label : ∀ i ∈ indices n, ∀ u, (q-p)*u-p*i=l → u=H i)
    (index : ∀ i ∈ indices n, (q-p)*H i-p*i=l → min a.val b.val ≤ i ∧ i ≤ max a.val b.val) :
    ExtremalRow n p q l (min (-a.val-H a) (-b.val-H b)) (max (-a.val-H a) (-b.val-H b)) := by
  have hq : 0<q := by omega
  have den : 0<q-p := by omega
  have mem (i : indices n) : -(n:ℤ) ≤ -i.val ∧ -i.val ≤ (n:ℤ)+1 := by
    obtain ⟨il,ir⟩ := Finset.mem_Icc.mp i.property
    omega
  have good (i : indices n) (he : (q-p)*H i-p*i.val=l) : feasible n p q l (-i.val-H i) := by
    apply (slopeCriterion (by positivity : 0 ≤ (n:ℤ)) hp hh level).mp
    have atRow : (q-p)*H i+p*(-i.val)=l := by linarith only [he]
    exact ⟨H i,-i.val,firstEndpointBound (by positivity) hp hh level (mem i) atRow,mem i,rfl,atRow⟩
  have ant (i j : ℤ) (ord : i≤j) (ri : (q-p)*H i-p*i=l) (rj : (q-p)*H j-p*j=l) :
      -j-H j ≤ -i-H i := by
    apply (mul_le_mul_iff_right₀ den).mp
    nlinarith only [ri,rj,mul_le_mul_of_nonneg_left ord hq.le]
  have both (m : ℤ) (hm : feasible n p q l m) :
      min (-a.val-H a) (-b.val-H b) ≤ m ∧ m ≤ max (-a.val-H a) (-b.val-H b) := by
    obtain ⟨u,v,_,hv,rfl,eq⟩ := (slopeCriterion (by positivity : 0 ≤ (n:ℤ)) hp hh level).mpr hm
    have hv' : -v ∈ indices n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have raw : (q-p)*u-p*(-v)=l := by linarith only [eq]
    have eu := label (-v) hv' u raw
    rw [eu] at raw ⊢
    obtain ⟨il,ir⟩ := index _ hv' raw
    rcases le_total a.val b.val with ab|ba
    · rw [min_eq_left ab] at il
      rw [max_eq_right ab] at ir
      simpa using And.intro ((min_le_right (-a.val-H a) (-b.val-H b)).trans (ant (-v) b ir raw hb))
        ((ant a (-v) il ha raw).trans (le_max_left (-a.val-H a) (-b.val-H b)))
    · rw [min_eq_right ba] at il
      rw [max_eq_left ba] at ir
      simpa using And.intro ((min_le_left (-a.val-H a) (-b.val-H b)).trans (ant (-v) a ir raw ha))
        ((ant b (-v) il hb raw).trans (le_max_right (-a.val-H a) (-b.val-H b)))
  rcases le_total (-a.val-H a) (-b.val-H b) with ab|ba
  · exact ⟨by simpa only [min_eq_left ab] using good a ha,
      by simpa only [max_eq_right ab] using good b hb,both⟩
  · exact ⟨by simpa only [min_eq_right ba] using good b hb,
      by simpa only [max_eq_left ba] using good a ha,both⟩

private theorem uniqueAtLevel {B p i u v k : ℤ} (pos : 0<B)
    (span : k+1-B ≤ B*v-p*i ∧ B*v-p*i ≤ k) :
    (B*u-p*i=k → u=v) ∧ (B*u-p*i=k+1 → u=v+1) := by
  constructor <;> intro eq <;> apply le_antisymm <;> by_contra! fail
  · have := mul_le_mul_of_nonneg_left (show v+1≤u by omega) pos.le
    nlinarith only [this,span.1,eq]
  · have := mul_le_mul_of_nonneg_left (show u+1≤v by omega) pos.le
    nlinarith only [this,span.2,eq,pos]
  · have := mul_le_mul_of_nonneg_left (show v+2≤u by omega) pos.le
    nlinarith only [this,span.1,eq,pos]
  · have := mul_le_mul_of_nonneg_left (show u≤v by omega) pos.le
    nlinarith only [this,span.2,eq]

theorem extremalRows {n : ℕ} {z : Point} (hz : z∈openRegions n) (half : z.1<1/2)
    {a b c d : indices n} {p q k : ℤ}
    (rows : Rows (indices n) (labels z) a b c d p q k)
    (cover : fourBounds (indices n) (labels z) a b c d) :
    ExtremalRow n p q k (min (-a.val-labels z a) (-b.val-labels z b))
      (max (-a.val-labels z a) (-b.val-labels z b)) ∧
    ExtremalRow n p q (k+1) (min (-c.val-(labels z c+1)) (-d.val-(labels z d+1)))
      (max (-c.val-(labels z c+1)) (-d.val-(labels z d+1))) := by
  have den : 0<q-p := by linarith only [rows.positive,rows.half]
  have le := levelBounds hz half rows
  have ne : (indices n).Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  refine ⟨gridRow rows.positive rows.half ⟨le.1,by omega⟩ (labels z) a b rows.lowerA rows.lowerB
    (fun i hi u => (uniqueAtLevel (u:=u) den (rows.strip i hi)).1)
    (fun i hi => lowerIndexRange ne rows cover hi),?_⟩
  exact gridRow rows.positive rows.half ⟨by omega,le.2⟩ (fun i => labels z i+1) c d
    rows.upperC rows.upperD (fun i hi u => (uniqueAtLevel (u:=u) den (rows.strip i hi)).2)
    (fun i hi => upperIndexRange ne rows cover hi)

theorem regionWithPivot {n : ℕ} {z : Point} (hz : z∈openRegions n) (half : z.1<1/2) :
    ∃ a b c d : indices n,
      (∀ x y : ℝ, 0<x → x<1/2 →
        ((∀ k ∈ indices n, CrossMidline.height x (labels z k) (-k)<y ∧
          y<CrossMidline.height x (labels z k+1) (-k)) ↔
        (CrossMidline.height x (labels z a) (-a.val)<y ∧ CrossMidline.height x (labels z b) (-b.val)<y ∧
         y<CrossMidline.height x (labels z c+1) (-c.val) ∧ y<CrossMidline.height x (labels z d+1) (-d.val)))) ∧
      fourBounds (indices n) (labels z) a b c d ∧
      (a≠b → c≠d → ∃ p q k, Rows (indices n) (labels z) a b c d p q k) := by
  have ne : (indices n).Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have dom : (slopes (indices n) (labels z)).Nonempty := ⟨_,regionSlope hz half⟩
  obtain ⟨a,b,c,d,cover,pivot⟩ := chartPivot ne
    (fun i hi j hj k l r => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans l,r.trans (Finset.mem_Icc.mp hj).2⟩) dom
  exact ⟨a,b,c,d,physicalCuts ne cover dom,cover,pivot⟩

end CrossPivot

end

section

namespace CrossFarey

theorem alignedCoprime {q s p X S r Y : ℤ} (hr : IsCoprime s r)
    (align : s*Y=r*S) (det : q*X-p*S=1 ∨ q*X-p*S= -1) : IsCoprime q s := by
  have h : s ∣ r*S := ⟨Y,align.symm⟩
  obtain ⟨g,hg⟩ := hr.dvd_of_dvd_mul_left h
  subst S
  rcases det with h | h
  · exact ⟨X,-p*g,by linarith only [h]⟩
  · exact ⟨-X,p*g,by linarith only [h]⟩

theorem decompose {d s A U P M gp gm up um : ℤ} (hs : 0 < s)
    (cop : IsCoprime s d) (balance : P-M=s*A-d*U)
    (plus : P=0 ∨ d*gp=s*up-1) (minus : M=0 ∨ d*gm=s*um+1)
    (remPos : 0 < U-P*gp-M*gm) :
    ∃ K : ℤ, 0 < K ∧ U=K*s+P*gp+M*gm ∧ A=K*d+P*up+M*um := by
  have ep : P*(d*gp) = P*(s*up-1) := by rcases plus with h|h <;> simp [h]
  have em : M*(d*gm) = M*(s*um+1) := by rcases minus with h|h <;> simp [h]
  have eq : d*(U-P*gp-M*gm)=s*(A-P*up-M*um) := by linarith only [balance,ep,em]
  obtain ⟨K,hK⟩ := cop.dvd_of_dvd_mul_left (show s ∣ d*(U-P*gp-M*gm) from ⟨_,eq⟩)
  refine ⟨K,?_,by linarith only [hK],?_⟩
  · rw [hK] at remPos
    exact pos_of_mul_pos_right remPos hs.le
  · rw [hK] at eq
    have h : s*(K*d)=s*(A-P*up-M*um) := by linarith only [eq]
    have := mul_left_cancel₀ hs.ne' h
    linarith only [this]

end CrossFarey

namespace CrossFarey

theorem positiveRigidity {K D P M : ℤ} (hk : 0<K) (hd : 0<D)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (bound : K*D+P+M ≤ 1) :
    K=1 ∧ D=1 ∧ P=0 ∧ M=0 := by
  have h := mul_nonneg (show 0 ≤ K-1 by omega) (show 0 ≤ D-1 by omega)
  have hs : K+D+P+M ≤ 2 := by linarith only [h,bound]
  omega

theorem signedRigidity {K D P M : ℤ} (hk : 0<K) (hd : D≠0)
    (hp : 0 ≤ D*P) (hm : 0 ≤ D*M) (bound : |K*D+P+M| ≤ 1) :
    K=1 ∧ |D|=1 ∧ P=0 ∧ M=0 := by
  rw [abs_le] at bound
  rcases lt_or_gt_of_ne hd with neg | pos
  · have p : P ≤ 0 := by by_contra! h; exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos neg h)
    have m : M ≤ 0 := by by_contra! h; exact (not_lt_of_ge hm) (mul_neg_of_neg_of_pos neg h)
    have h := positiveRigidity (D := -D) (P := -P) (M := -M) hk (by omega) (by omega) (by omega) (by linarith only [bound.1])
    rw [abs_of_neg neg]
    omega
  · have p := nonneg_of_mul_nonneg_right hp pos
    have m := nonneg_of_mul_nonneg_right hm pos
    simpa [abs_of_pos pos] using positiveRigidity hk pos p m bound.2

end CrossFarey


namespace CrossFarey

theorem determinantSign {s d u g : ℤ} (hs : 0< s) (hg : 2≤g)
    (hd : 2*d-s ≠ 0) (det : d*g-s*u=1 ∨ d*g-s*u= -1) :
    0 ≤ (2*d-s)*(2*u-g) := by
  rcases lt_or_gt_of_ne hd with neg | pos
  · apply mul_nonneg_of_nonpos_of_nonpos neg.le
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right (show 2*d-s ≤ -1 by omega) (show 0 ≤ g by omega)
    have h₂ := mul_pos hs h
    rcases det with t | t <;> nlinarith only [h₁,h₂,t,hg]
  · apply mul_nonneg pos.le
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 2*d-s by omega) (show 0 ≤ g by omega)
    have h₂ := mul_neg_of_pos_of_neg hs h
    rcases det with t | t <;> nlinarith only [h₁,h₂,t,hg]

theorem usedDenominator {d s u g : ℤ} (hg : 2≤g) (mid : 2*u=g)
    (near : |2*d-s|=1) (det : d*g-s*u=1 ∨ d*g-s*u= -1) : g=2 := by
  have eq : (2*d-s)*g=2*(d*g-s*u) := by rw [← mid]; ring
  rcases le_total 0 (2*d-s) with h | h
  · rw [abs_of_nonneg h] at near
    rw [near] at eq
    omega
  · rw [abs_of_nonpos h] at near
    rw [show 2*d-s= -1 by omega] at eq
    omega

end CrossFarey

namespace CrossFarey

theorem widthFormula {d s A U P M gp gm up um : ℤ}
    (hs : 2< s) (cop : IsCoprime s d) (p0 : 0≤P) (m0 : 0≤M)
    (balance : P-M=s*A-d*U)
    (plus : P=0 ∨ (2≤gp ∧ d*gp=s*up-1))
    (minus : M=0 ∨ (2≤gm ∧ d*gm=s*um+1))
    (remPos : 0<U-P*gp-M*gm) (small : |2*A-U|≤1) :
    U=s+2*(P+M) ∧ |2*d-s|=1 ∧ (P=0 ∨ M=0) := by
  have hd : 2*d-s ≠ 0 := by
    intro h
    obtain ⟨a,b,eq⟩ := cop
    have div : d ∣ 1 := ⟨2*a+b,by rw [show s=2*d by omega] at eq; linarith only [eq]⟩
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) div
    omega
  obtain ⟨K,hk,hU,hA⟩ := decompose (by omega) cop balance
    (plus.imp id And.right) (minus.imp id And.right) remPos
  have sign (N g u : ℤ) (hn : 0≤N)
      (active : N=0 ∨ (2≤g ∧ (d*g-s*u=1 ∨ d*g-s*u= -1))) :
      0 ≤ (2*d-s)*(N*(2*u-g)) := by
    rcases active with rfl | ⟨hg,det⟩
    · simp
    · rw [mul_left_comm]
      exact mul_nonneg hn (determinantSign (by omega) hg hd det)
  have hp := sign P gp up p0 (by rcases plus with h|⟨g,e⟩; exact Or.inl h; exact Or.inr ⟨g,Or.inr (by omega)⟩)
  have hm := sign M gm um m0 (by rcases minus with h|⟨g,e⟩; exact Or.inl h; exact Or.inr ⟨g,Or.inl (by omega)⟩)
  have eq : 2*A-U=K*(2*d-s)+P*(2*up-gp)+M*(2*um-gm) := by linarith only [hU,hA]
  rw [eq] at small
  obtain ⟨rfl,near,zp,zm⟩ := signedRigidity hk hd hp hm small
  have cp : P=0 ∨ (gp=2 ∧ up=1) := by
    by_cases h : P=0
    · exact Or.inl h
    obtain ⟨g,e⟩ := plus.resolve_left h
    have mid := (mul_eq_zero.mp zp).resolve_left h
    have den := usedDenominator g (by omega) near (Or.inr (by omega : d*gp-s*up= -1))
    exact Or.inr ⟨den,by omega⟩
  have cm : M=0 ∨ (gm=2 ∧ um=1) := by
    by_cases h : M=0
    · exact Or.inl h
    obtain ⟨g,e⟩ := minus.resolve_left h
    have mid := (mul_eq_zero.mp zm).resolve_left h
    have den := usedDenominator g (by omega) near (Or.inl (by omega : d*gm-s*um=1))
    exact Or.inr ⟨den,by omega⟩
  refine ⟨?_,near,?_⟩
  · rcases cp with h|⟨h,_⟩ <;> rcases cm with t|⟨t,_⟩ <;> rw [hU] <;> simp only [h,t] <;> ring
  · by_contra! both
    obtain ⟨rfl,rfl⟩ := cp.resolve_left both.1
    obtain ⟨rfl,rfl⟩ := cm.resolve_left both.2
    have e := (plus.resolve_left both.1).2
    have f := (minus.resolve_left both.2).2
    omega

end CrossFarey

namespace CrossFarey

theorem oddDenominatorBound {q s e left right : ℤ}
    (hs : 0< s) (size : s*(left+right)=s*q) (hl : 2≤left) (hr : 2≤right)
    (near : |2*e-q|=1) : 5≤q := by
  have := mul_left_cancel₀ hs.ne' size
  rcases le_total 0 (2*e-q) with h|h
  · rw [abs_of_nonneg h] at near
    omega
  · rw [abs_of_nonpos h] at near
    omega

theorem excludeTwoOffsets {q s J : ℤ} (hq : 5≤q) (hs : 5≤ s) (hj : 1≤J)
    (spread : q*(s+2*J)-4*s < 2*q+2) : False := by
  have margin := mul_nonneg (show 0≤q-5 by omega) (show 0≤ s by omega)
  have weight := mul_le_mul_of_nonneg_left hj (show 0≤q by omega)
  nlinarith only [spread,margin,weight,hs]

theorem alignedPair {s d b t : ℤ} (hs : 5≤ s) (hb : 0<b) (ht : 0<t)
    (total : b+t=s) (near : |2*d-s|=1) (det : s ∣ d*b-1) :
    (b=2 ∧ t=s-2) ∨ (t=2 ∧ b=s-2) := by
  obtain ⟨k,hk⟩ := det
  have eq : (2*d-s)*b-2=s*(2*k-b) := by linarith only [hk]
  rcases le_total 0 (2*d-s) with h|h
  · rw [abs_of_nonneg h] at near
    rw [near,one_mul] at eq
    have small : 2*k-b=0 := by
      by_contra! bad
      rcases lt_or_gt_of_ne bad with neg|pos
      · have := mul_le_mul_of_nonneg_left (show 2*k-b≤ -1 by omega) (show 0≤ s by omega)
        nlinarith only [this,eq,hb,hs]
      · have := mul_le_mul_of_nonneg_left (show 1≤2*k-b by omega) (show 0≤ s by omega)
        nlinarith only [this,eq,total,ht]
    rw [small,mul_zero] at eq
    omega
  · rw [abs_of_nonpos h] at near
    rw [show 2*d-s= -1 by omega,neg_one_mul] at eq
    have small : 2*k-b= -1 := by
      by_contra! bad
      rcases lt_or_gt_of_ne bad with neg|pos
      · have := mul_le_mul_of_nonneg_left (show 2*k-b≤ -2 by omega) (show 0≤ s by omega)
        nlinarith only [this,eq,total,ht,hs]
      · have := mul_nonneg (show 0≤ s by omega) (show 0≤2*k-b by omega)
        linarith only [this,eq,hb]
    rw [small] at eq
    omega

end CrossFarey

end

section

namespace CrossTips

/-- Intersection of two integer-intercept lines whose pivot heights differ
by one numerator unit. A signed slope difference handles both tips. -/
theorem tipCoordinates (p q k a c u v : ℤ) (hq : 0<q) (diff : a≠c)
    (lower : q*u+p*a=k) (upper : q*v+p*c=k+1) :
    ∃ X Y : ℤ, q*X-p*(a-c)=1 ∧ q*Y-k*(a-c)=a ∧
      ∀ x y : ℝ, (y=(a:ℝ)*x+u ∧ y=(c:ℝ)*x+v) ↔
        x=X/((a:ℝ)-c) ∧ y=Y/((a:ℝ)-c) := by
  let X := v-u
  let Y := a*v-c*u
  have xdet : q*X-p*(a-c)=1 := by dsimp [X]; linarith only [lower,upper]
  have ydet : q*Y-k*(a-c)=a := by
    dsimp [Y]
    nlinarith only [congrArg (fun z : ℤ => a*z) upper,congrArg (fun z : ℤ => c*z) lower]
  refine ⟨X,Y,xdet,ydet,?_⟩
  intro x y
  have den : (a:ℝ)-c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  dsimp [X,Y]
  push_cast
  constructor
  · rintro ⟨l,r⟩
    constructor <;> apply (eq_div_iff den).mpr
    · linarith only [l,r]
    · nlinarith only [congrArg (fun z : ℝ => (c:ℝ)*z) l,congrArg (fun z : ℝ => (a:ℝ)*z) r]
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp [den] <;> ring

end CrossTips

namespace CrossTips

theorem offsetBalance {q s k r a b A U SL SR YL YR : ℤ} (hq : q≠0)
    (left : q*YL-k*SL= -a) (right : q*YR-k*SR=b)
    (row : b-a=q*A) (total : SL+SR=q*U) :
    (s*YL-r*SL)+(s*YR-r*SR)=s*A-(q*r-k*s)*U := by
  have ysum : YL+YR=k*U+A := by
    apply mul_left_cancel₀ hq
    nlinarith only [left,right,row,congrArg (fun v : ℤ => k*v) total]
  calc
    _ = s*(YL+YR)-r*(SL+SR) := by ring
    _ = _ := by rw [ysum,total]; ring

theorem positiveRemainder {SL SR q s U jl jr tl tr : ℤ}
    (hq : 0<q) (hs : 0 < s) (total : SL+SR=q*U)
    (left : |jl| *(q*tl)+2*s ≤ SL) (right : |jr| *(q*tr)+2*s ≤ SR) :
    0<U-|jl| *tl-|jr| *tr := by
  by_contra! hn
  have := mul_nonpos_of_nonneg_of_nonpos hq.le hn
  nlinarith only [this,left,right,total,hs]

end CrossTips

namespace CrossTips

theorem integralWidth {s q r S Y j : ℤ} (hs : 0 < s) (cop : IsCoprime s r)
    (offset : j=s*Y-r*S)
    (positive : 0<j → s ∣ 2*q*r+1) (negative : j<0 → s ∣ 2*q*r-1)
    (margin : 2*q*abs j+2*s ≤ S) :
    ∃ w : ℤ, 2 ≤ w ∧ S=2*q*abs j+s*w := by
  have divis : s ∣ S-2*q*abs j := by
    rcases lt_trichotomy j 0 with neg|zero|pos
    · obtain ⟨k,hk⟩ := negative neg
      rw [abs_of_neg neg]
      use 2*q*Y-k*S
      nlinarith only [congrArg (fun v : ℤ => 2*q*v) offset,congrArg (fun v : ℤ => v*S) hk]
    · rw [zero,abs_zero,mul_zero,sub_zero]
      apply cop.dvd_of_dvd_mul_left
      exact ⟨Y,by linarith only [zero,offset]⟩
    · obtain ⟨k,hk⟩ := positive pos
      rw [abs_of_pos pos]
      use k*S-2*q*Y
      nlinarith only [congrArg (fun v : ℤ => 2*q*v) offset,congrArg (fun v : ℤ => v*S) hk]
  obtain ⟨w,he⟩ := divis
  refine ⟨w,?_,by linarith only [he]⟩
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [margin,he]

end CrossTips


namespace CrossTips

/-- For two tips on the same rational coordinate p/q, their integer
numerators determine the slopes of all four supporting lines. -/
theorem alignedTipSlopes {p q s l e B T XB XT a b c f : ℤ}
    (hq : q ≠ 0) (gap : e=s*p-l*q)
    (bottom : q*XB=p*(q*B)) (top : q*XT=p*(q*T))
    (aTip : s*XB-l*(q*B)= -a) (bTip : s*XT-l*(q*T)=b)
    (cTip : s*XT-(l+1)*(q*T)=c) (fTip : s*XB-(l+1)*(q*B)= -f) :
    a= -e*B ∧ b=e*T ∧ c= -(q-e)*T ∧ f=(q-e)*B := by
  have xB : XB=p*B := mul_left_cancel₀ hq (by rw [bottom]; ring)
  have xT : XT=p*T := mul_left_cancel₀ hq (by rw [top]; ring)
  subst XB
  subst XT
  subst e
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [aTip,bTip,cTip,fTip]

end CrossTips

end

section

namespace CrossGap

/-- Two successive strict-containment margins exceed the maximum difference
between the opposite slope gaps of one quadrilateral. -/
theorem excludeChain (q s first middle last : ℤ) (hs : 1 ≤ s)
    (h₁ : middle + 2*s ≤ first) (h₂ : last + 2*q ≤ middle)
    (spread : first - last < 2*q + 2) : False := by
  omega

/-- Adjacent fractions of denominators at least two cannot strictly
straddle one half when their determinant equals one. -/
theorem halfNotBetween (d s u g : ℤ) (hs : 2 ≤ s) (hg : 2 ≤ g)
    (det : u*s - d*g = 1) (left : 2*d < s) (right : g < 2*u) : False := by
  have h₁ : g ≤ (s-2*d)*g := by nlinarith [mul_nonneg (show 0 ≤ s-2*d-1 by omega) (show 0 ≤ g by omega)]
  have h₂ : s ≤ (2*u-g)*s := by nlinarith [mul_nonneg (show 0 ≤ 2*u-g-1 by omega) (show 0 ≤ s by omega)]
  nlinarith

/-- The two row endpoint shifts cannot both obey the rounding bound in
the fully aligned configuration. The signs record the two possible
orders of the gaps and the two possible central residues. -/
theorem excludeAligned (q s x y D E : ℤ) (hq : 5 ≤ q) (hs : 5 ≤ s)
    (hd : D = s-4 ∨ D = -(s-4)) (he : E = 1 ∨ E = -1)
    (hx : 2*x = q*D + E*s) (hy : 2*y = -(q*D) + E*s)
    (bx : |x| ≤ s-1) (by' : |y| ≤ s-1) : False := by
  have hprod := mul_nonneg (show 0 ≤ q-5 by omega) (show 0 ≤ s-4 by omega)
  rw [abs_le] at bx by'
  rcases hd with h | h <;> rcases he with k | k <;> subst D <;> subst E <;> nlinarith

end CrossGap

end

section

namespace CrossExclusion

theorem alignedImpossible {q s e d B T : ℤ} (hq : 5 ≤ q) (hs : 5 ≤ s)
    (hb : 0 < B) (ht : 0 < T) (total : B+T=s)
    (nd : |2*d-s|=1) (ne : |2*e-q|=1) (det : s ∣ d*B-1)
    (first : |(q-e)*B-e*T| ≤ s-1) (second : abs (-e*B+(q-e)*T) ≤ s-1) : False := by
  have pair := CrossFarey.alignedPair hs hb ht total nd det
  apply CrossGap.excludeAligned q s ((q-e)*B-e*T) (-e*B+(q-e)*T) (B-T) (q-2*e) hq hs
  · omega
  · rcases le_total 0 (2*e-q) with h|h
    · rw [abs_of_nonneg h] at ne
      omega
    · rw [abs_of_nonpos h] at ne
      omega
  · rw [← total]
    ring
  · rw [← total]
    ring
  · exact first
  · exact second

end CrossExclusion


namespace CrossExclusion

/-- Neighboring rows cannot have the four extremal slopes forced by two aligned tips. -/
theorem noAlignedRows {n r k q s e d B T : ℤ}
    (hq : 5 ≤ q) (hs : 5 ≤ s) (hr : 0 < r) (half : 2*r < s)
    (hb : 0 < B) (ht : 0 < T) (total : B+T=s)
    (nd : |2*d-s|=1) (ne : |2*e-q|=1) (det : s ∣ d*B-1)
    (ha : CrossSlopes.feasible n r s k (-e*B))
    (hz : CrossSlopes.feasible n r s k (e*T))
    (hc : CrossSlopes.feasible n r s (k+1) (-(q-e)*T))
    (hf : CrossSlopes.feasible n r s (k+1) ((q-e)*B))
    (lower : ∀ m, CrossSlopes.feasible n r s k m → -e*B ≤ m ∧ m ≤ e*T)
    (upper : ∀ m, CrossSlopes.feasible n r s (k+1) m → -(q-e)*T ≤ m ∧ m ≤ (q-e)*B) :
    False := by
  obtain ⟨lo,hi⟩ := CrossSlopes.adjacentEndpoints hr half ha hz hc hf
    (fun m h => (lower m h).1) (fun m h => (lower m h).2)
    (fun m h => (upper m h).1) (fun m h => (upper m h).2)
  apply alignedImpossible hq hs hb ht total nd ne det
  · rwa [← abs_neg, show -((q-e)*B-e*T) = e*T-(q-e)*B by ring]
  · rwa [show -e*B+(q-e)*T = -e*B-(-(q-e)*T) by ring]

end CrossExclusion

end

section

namespace CrossSlice

/-- Strict containment between two integer-intercept lines at a rational
point leaves a numerator of at least one on each side. -/
theorem sliceMargin {S s T j X Y m u m' u' : ℤ} (hS : 0 < S) (hs : 0 < s)
    (low : (m:ℝ)*(Y/S)+u < (X:ℝ)/S)
    (high : (X:ℝ)/S < (m':ℝ)*(Y/S)+u')
    (width : (m':ℝ)*(Y/S)+u'-((m:ℝ)*(Y/S)+u) =
        ((S:ℝ)-(|j|:ℤ)*T)/(s*S)) : |j| *T+2*s ≤ S := by
  have pos : 0 < (S:ℝ) := by exact_mod_cast hS
  have pos' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have lower : m*Y+u*S < X := by
    field_simp [pos.ne'] at low
    exact_mod_cast (show (m:ℝ)*Y+u*S < X by linarith only [low])
  have upper : X < m'*Y+u'*S := by
    field_simp [pos.ne'] at high
    exact_mod_cast (show (X:ℝ) < (m':ℝ)*Y+u'*S by linarith only [high])
  have gap : 2 ≤ (m'*Y+u'*S)-(m*Y+u*S) := by omega
  have ident : ((m'*Y+u'*S)-(m*Y+u*S))*s = S-|j| *T := by
    field_simp [pos.ne',pos'] at width
    apply Int.cast_injective (α := ℝ)
    push_cast at width ⊢
    linarith only [width]
  nlinarith only [mul_le_mul_of_nonneg_right gap hs.le,ident]

end CrossSlice



namespace CrossSlice

theorem marginFromPivot {S s T r j X Y m u m' u' : ℤ} (hS : 0<S) (hs : 0 < s)
    (offset : j=s*Y-r*S)
    (atPivot : (m'-m)*r+(u'-u)*s=1)
    (direction : (0 ≤ j ∧ m-m'=T) ∨ (j ≤ 0 ∧ m'-m=T))
    (low : (m:ℝ)*(Y/S)+u < (X:ℝ)/S)
    (high : (X:ℝ)/S < (m':ℝ)*(Y/S)+u') : |j| *T+2*s ≤ S := by
  apply sliceMargin hS hs low high
  have algebra : ((m'-m)*Y+(u'-u)*S)*s = S+(m'-m)*j := by
    nlinarith only [congrArg (fun v : ℤ => v*S) atPivot,
      congrArg (fun v : ℤ => (m'-m)*v) offset]
  have width : ((m'-m)*Y+(u'-u)*S)*s = S-|j| *T := by
    rcases direction with ⟨pos,dir⟩|⟨neg,dir⟩
    · rw [abs_of_nonneg pos,← dir]
      linarith only [algebra]
    · rw [abs_of_nonpos neg,← dir]
      linarith only [algebra]
  have posS : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have poss : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rify at width
  field_simp [posS,poss]
  push_cast
  linarith only [width]

end CrossSlice

end

section

namespace CrossOffset

def sign (i : Bool) : ℤ := if i then 1 else -1
def direction (j : ℤ) : Bool := decide (0 < j)
def part (i : Bool) (j : ℤ) : ℤ := if i then max j 0 else max (-j) 0

/-- Integer coordinates of the two lateral tips of a four-line chamber
and its two adjacent rows of supporting slopes. False labels the left tip. -/
structure Pivot where
  p : ℤ
  q : ℤ
  k : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  A : ℤ
  U : ℤ
  X : Bool → ℤ
  Y : Bool → ℤ
  S : Bool → ℤ
  den : 2 < q
  cop : IsCoprime q p
  pos : ∀ i, 0 < S i
  xdet : ∀ i, q*X i-p*S i=sign i
  ydet : ∀ i, q*Y i-k*S i=if i then b else -a
  yupper : ∀ i, q*Y i-(k+1)*S i=if i then c else -f
  row : b-a=q*A
  total : S false+S true=q*U
  small : |2*A-U|≤1
  spread : |S false-S true|<2*q+2
  adjacent : |a-c|≤q-1 ∧ |b-f|≤q-1

namespace Pivot

def j (V H : Pivot) (i : Bool) := H.q*V.Y i-H.p*V.S i
def d (V H : Pivot) := V.q*H.p-V.k*H.q
def mass (V H : Pivot) (t : Bool) := part t (V.j H false)+part t (V.j H true)
def g (V H : Pivot) (t : Bool) := H.S t / V.q
def u (V H : Pivot) (t : Bool) := H.X t-V.k*V.g H t
def Margins (V H : Pivot) := ∀ i, |V.j H i| *H.S (direction (V.j H i))+2*H.q ≤ V.S i

theorem spreadAny (V : Pivot) (i k : Bool) : V.S i-V.S k<2*V.q+2 := by
  have h := abs_lt.mp V.spread
  have := V.den
  cases i <;> cases k <;> omega

theorem targetZero {V H : Pivot} (vh : V.Margins H) (hv : H.Margins V)
    (i : Bool) (use : V.j H i ≠ 0) : H.j V (direction (V.j H i)) = 0 := by
  let t := direction (V.j H i)
  let k := direction (H.j V t)
  by_contra bad
  have b₁ := vh i
  have b₂ := hv t
  change |V.j H i| *H.S t+2*H.q≤V.S i at b₁
  change |H.j V t| *V.S k+2*V.q≤H.S t at b₂
  have a₁ : 1≤|V.j H i| := by
    rcases le_total 0 (V.j H i) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have a₂ : 1≤|H.j V t| := by
    change H.j V t ≠ 0 at bad
    rcases le_total 0 (H.j V t) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  apply CrossGap.excludeChain V.q H.q (V.S i) (H.S t) (V.S k) (by have := H.den; omega) _ _ (V.spreadAny i k)
  · have := mul_le_mul_of_nonneg_right a₁ (H.pos t).le
    linarith only [this,b₁]
  · have := mul_le_mul_of_nonneg_right a₂ (V.pos k).le
    linarith only [this,b₂]

theorem coprimeFromZero {V H : Pivot} (i : Bool) (h : V.j H i=0) : IsCoprime V.q H.q := by
  have ht := V.xdet i
  apply CrossFarey.alignedCoprime (X:=V.X i) (p:=V.p) H.cop
    (show H.q*V.Y i=H.p*V.S i by simpa [j,sub_eq_zero] using h)
  cases i
  · exact Or.inr ht
  · exact Or.inl ht

theorem pairCoprime {V H : Pivot} (vh : V.Margins H) (hv : H.Margins V) : IsCoprime V.q H.q := by
  by_cases h : V.j H false=0
  · exact coprimeFromZero false h
  · exact (coprimeFromZero _ (targetZero vh hv false h)).symm

theorem residueCoprime (V H : Pivot) (pair : IsCoprime V.q H.q) : IsCoprime H.q (V.d H) := by
  obtain ⟨a,b,hab⟩ := pair.symm.mul_right H.cop
  exact ⟨a+b*V.k,b,by dsimp [d]; linarith only [hab]⟩

theorem selectedGap {V H : Pivot} (hv : H.Margins V) (t : Bool) (h : H.j V t=0) :
    H.S t=V.q*V.g H t ∧ 2≤V.g H t ∧ V.d H*V.g H t=H.q*V.u H t-sign t := by
  have hq : 0<V.q := by have := V.den; omega
  have dv := V.cop.dvd_of_dvd_mul_left (show V.q ∣ V.p*H.S t from ⟨H.Y t,by dsimp [j] at h; linarith only [h]⟩)
  have eq : V.q*V.g H t=H.S t := Int.mul_ediv_cancel' dv
  have margin := hv t
  rw [h,abs_zero,zero_mul,zero_add,←eq] at margin
  have ev := H.xdet t
  rw [←eq] at ev
  refine ⟨eq.symm,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [margin]
  · dsimp [d,u]
    linarith only [ev]

theorem massActive {V H : Pivot} (vh : V.Margins H) (hv : H.Margins V)
    (t : Bool) (nonzero : V.mass H t ≠ 0) : H.j V t=0 := by
  have pick : ∃ i : Bool, V.j H i≠0 ∧ direction (V.j H i)=t := by
    by_contra! neg
    have left := neg false
    have right := neg true
    cases t <;> simp [mass,part,direction] at left right nonzero <;> omega
  obtain ⟨i,hi,rfl⟩ := pick
  exact targetZero vh hv i hi

end Pivot
end CrossOffset

end

section

namespace CrossOffset

/-- The four supporting lines at two consecutive central heights. Slopes
are listed from least to greatest in each row. -/
structure Chamber (n : ℤ) where
  p : ℤ
  q : ℤ
  k : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  ua : ℤ
  ub : ℤ
  uc : ℤ
  uf : ℤ
  pos : 0<p
  half : 2*p<q
  cop : IsCoprime q p
  la : q*ua+p*a=k
  lb : q*ub+p*b=k
  lc : q*uc+p*c=k+1
  lf : q*uf+p*f=k+1
  ha : CrossSlopes.feasible n p q k a
  hb : CrossSlopes.feasible n p q k b
  hc : CrossSlopes.feasible n p q (k+1) c
  hf : CrossSlopes.feasible n p q (k+1) f
  lower : ∀ m,CrossSlopes.feasible n p q k m → a ≤ m ∧ m ≤ b
  upper : ∀ m,CrossSlopes.feasible n p q (k+1) m → c ≤ m ∧ m ≤ f
  negative : a<0 ∧ c<0
  positive : 0<b ∧ 0<f

namespace Chamber

def X {n : ℤ} (V : Chamber n) (i : Bool) := if i then V.uc-V.ub else V.ua-V.uf
def Y {n : ℤ} (V : Chamber n) (i : Bool) := if i then V.b*V.uc-V.c*V.ub else V.f*V.ua-V.a*V.uf
def S {n : ℤ} (V : Chamber n) (i : Bool) := if i then V.b-V.c else V.f-V.a

/-- Both rational tips of the first chamber satisfy all four transposed
supporting half-plane inequalities of the second chamber strictly. -/
def TipsInside {n m : ℤ} (V : Chamber n) (H : Chamber m) :=
  ∀ i : Bool,
    (H.a:ℝ)*((V.Y i:ℝ)/V.S i)+H.ua < (V.X i:ℝ)/V.S i ∧
    (H.b:ℝ)*((V.Y i:ℝ)/V.S i)+H.ub < (V.X i:ℝ)/V.S i ∧
    (V.X i:ℝ)/V.S i < (H.c:ℝ)*((V.Y i:ℝ)/V.S i)+H.uc ∧
    (V.X i:ℝ)/V.S i < (H.f:ℝ)*((V.Y i:ℝ)/V.S i)+H.uf

noncomputable def pivot {n : ℤ} (V : Chamber n) : Pivot := by
  let A := (V.b-V.a)/V.q
  let B := (V.f-V.c)/V.q
  have lo : V.q*A=V.b-V.a := Int.mul_ediv_cancel' (CrossSlopes.slopeSpacing V.cop V.ha V.hb)
  have hi : V.q*B=V.f-V.c := Int.mul_ediv_cancel' (CrossSlopes.slopeSpacing V.cop V.hc V.hf)
  let left := fun m hm => (V.lower m hm).1
  let right := fun m hm => (V.lower m hm).2
  let left' := fun m hm => (V.upper m hm).1
  let right' := fun m hm => (V.upper m hm).2
  have rlo := CrossSlopes.rowWidth V.pos V.half V.ha V.hb left right lo.symm
  have rhi := CrossSlopes.rowWidth V.pos V.half V.hc V.hf left' right' hi.symm
  have hp := V.pos
  have hq := V.half
  have sm := CrossSlopes.compareWidths (by omega : 0<V.q-V.p) rlo rhi
  have el := CrossSlopes.extremeErrors V.pos V.half V.ha V.hb left right
  have eu := CrossSlopes.extremeErrors V.pos V.half V.hc V.hf left' right'
  have spr := CrossSlopes.adjacentSpread (by omega : 1 ≤ V.q-V.p) (abs_lt.mpr el) (abs_lt.mpr eu)
  have adj := CrossSlopes.adjacentEndpoints V.pos V.half V.ha V.hb V.hc V.hf left right left' right'
  refine ⟨V.p,V.q,V.k,V.a,V.b,V.c,V.f,A,A+B,V.X,V.Y,V.S,by omega,V.cop,?_,?_,?_,?_,lo.symm,?_,?_,?_,adj⟩
  · intro i
    have g := V.negative
    have h := V.positive
    cases i <;> simp [S] <;> omega
  · intro i
    cases i <;> simp [X,S,sign] <;> linarith only [V.la,V.lb,V.lc,V.lf]
  · intro i
    cases i <;> simp [Y,S]
    · nlinarith only [congrArg (fun z : ℤ => V.f*z) V.la,congrArg (fun z : ℤ => V.a*z) V.lf]
    · nlinarith only [congrArg (fun z : ℤ => V.b*z) V.lc,congrArg (fun z : ℤ => V.c*z) V.lb]
  · intro i
    cases i <;> simp [Y,S]
    · nlinarith only [congrArg (fun z : ℤ => V.f*z) V.la,congrArg (fun z : ℤ => V.a*z) V.lf]
    · nlinarith only [congrArg (fun z : ℤ => V.b*z) V.lc,congrArg (fun z : ℤ => V.c*z) V.lb]
  · simp [S]
    linarith only [lo,hi]
  · simpa [show 2*A-(A+B)=A-B by ring] using sm
  · simpa [S,show V.f-V.a-(V.b-V.c)=(V.c+V.f)-(V.a+V.b) by ring] using spr

theorem margins {n m : ℤ} {V : Chamber n} {H : Chamber m} (inside : V.TipsInside H) :
    V.pivot.Margins H.pivot := by
  intro i
  let j := H.q*V.Y i-H.p*V.S i
  change |j| *H.S (direction j)+2*H.q ≤ V.S i
  have den : 0<H.q := by have := H.pos; have := H.half; omega
  have si : 0<V.S i := V.pivot.pos i
  have e := inside i
  by_cases pos : 0<j
  · rw [show direction j=true by simp [direction,pos]]
    exact CrossSlice.marginFromPivot si den rfl (by linarith only [H.lb,H.lc] :
        (H.c-H.b)*H.p+(H.uc-H.ub)*H.q=1)
      (Or.inl ⟨pos.le,rfl⟩) e.2.1 e.2.2.1
  · rw [show direction j=false by simp [direction,pos]]
    exact CrossSlice.marginFromPivot si den rfl (by linarith only [H.la,H.lf] :
        (H.f-H.a)*H.p+(H.uf-H.ua)*H.q=1)
      (Or.inr ⟨by omega,rfl⟩) e.1 e.2.2.2

end Chamber
end CrossOffset

end

section

namespace CrossPivot
open CrossChart CrossSlopes CrossOffset CrossCombined
open OMA.S_oeis_a337641

def SamePair (A B C D : ℤ × ℤ) : Prop := (A=C ∧ B=D) ∨ (A=D ∧ B=C)

private def firstLine (A B : ℤ × ℤ) := if A.1 ≤ B.1 then A else B
private def lastLine (A B : ℤ × ℤ) := if A.1 ≤ B.1 then B else A

private theorem sorting (A B : ℤ × ℤ) :
    SamePair (firstLine A B) (lastLine A B) A B ∧
    (firstLine A B).1=min A.1 B.1 ∧ (lastLine A B).1=max A.1 B.1 := by
  by_cases e : A.1 ≤ B.1
  · simp [SamePair,firstLine,lastLine,e]
  · simp [SamePair,firstLine,lastLine,e,min_eq_right (le_of_not_ge e),max_eq_left (le_of_not_ge e)]

private theorem straddles {n p q k a b : ℤ} (hp : 0<p) (hh : 2*p<q)
    (cop : IsCoprime q p) (range : 0≤k ∧ k≤q)
    (row : ExtremalRow n p q k a b) (ord : a<b) (nz : a≠0 ∧ b≠0) : a<0 ∧ 0<b := by
  have width := Int.le_of_dvd (sub_pos.mpr ord) (slopeSpacing cop row.first row.last)
  have err := extremeErrors hp hh row.first row.last (fun m hm => (row.bounds m hm).1)
    (fun m hm => (row.bounds m hm).2)
  have den : 0 ≤ q-p := by omega
  have small : -(q+2)<a+b ∧ a+b<q+2 := by
    constructor <;> by_contra! bad
    · have mul := mul_le_mul_of_nonneg_left bad den
      nlinarith only [mul,err.1,hh,range.2]
    · have mul := mul_le_mul_of_nonneg_left bad den
      nlinarith only [mul,err.2,hh,range.1]
  omega

private theorem preparePair {n p q k : ℤ} {A B : ℤ × ℤ} (hp : 0<p) (hh : 2*p<q)
    (cop : IsCoprime q p) (range : 0≤k ∧ k≤q)
    (rows : ExtremalRow n p q k (min A.1 B.1) (max A.1 B.1))
    (eqA : q*A.2+p*A.1=k) (eqB : q*B.2+p*B.1=k)
    (diff : A.1≠B.1) (nz : A.1≠0 ∧ B.1≠0) :
    let L := firstLine A B
    let R := lastLine A B
    q*L.2+p*L.1=k ∧ q*R.2+p*R.1=k ∧ ExtremalRow n p q k L.1 R.1 ∧ L.1<0 ∧ 0<R.1 := by
  dsimp only
  obtain ⟨pair,ml,mr⟩ := sorting A B
  have same : ExtremalRow n p q k (firstLine A B).1 (lastLine A B).1 := by simpa only [ml,mr] using rows
  rcases pair with ⟨l,r⟩|⟨l,r⟩
  · simp only [l,r] at same ml mr ⊢
    have ord : A.1<B.1 := by have := min_le_right A.1 B.1; omega
    exact ⟨eqA,eqB,same,straddles hp hh cop range same ord nz⟩
  · simp only [l,r] at same ⊢
    rw [l] at ml
    have ord : B.1<A.1 := by have := min_le_left A.1 B.1; omega
    exact ⟨eqB,eqA,same,straddles hp hh cop range same ord ⟨nz.2,nz.1⟩⟩

def lowerLine (h : ℤ → ℤ) (a : ℤ) : ℤ × ℤ := (-a-h a,h a)
def upperLine (h : ℤ → ℤ) (a : ℤ) : ℤ × ℤ := (-a-(h a+1),h a+1)

private theorem differentSlopes {q p k i j u v : ℤ} (hq : 0<q) (ne : i≠j)
    (e : (q-p)*u-p*i=k) (f : (q-p)*v-p*j=k) : -i-u≠ -j-v := by
  intro same
  have prod : q*u=q*v := by
    nlinarith only [e,f,congrArg (fun z : ℤ => p*z) same]
  have equal := mul_left_cancel₀ hq.ne' prod
  omega

theorem chamberOfRows {n : ℕ} {z : Point} (hz : z∈openRegions n) (half : z.1<1/2)
    {a b c d : indices n} {p q k : ℤ} (rows : Rows (indices n) (labels z) a b c d p q k)
    (cover : fourBounds (indices n) (labels z) a b c d) (ab : a≠b) (cd : c≠d)
    (nz : (lowerLine (labels z) a).1≠0 ∧ (lowerLine (labels z) b).1≠0 ∧
      (upperLine (labels z) c).1≠0 ∧ (upperLine (labels z) d).1≠0) :
    ∃ V : Chamber n, V.p=p ∧ V.q=q ∧ V.k=k ∧
      SamePair (V.a,V.ua) (V.b,V.ub) (lowerLine (labels z) a) (lowerLine (labels z) b) ∧
      SamePair (V.c,V.uc) (V.f,V.uf) (upperLine (labels z) c) (upperLine (labels z) d) := by
  let A := lowerLine (labels z) a
  let B := lowerLine (labels z) b
  let C := upperLine (labels z) c
  let D := upperLine (labels z) d
  have den : 0<q := by linarith only [rows.positive,rows.half]
  obtain ⟨lev,lev'⟩ := levelBounds hz half rows
  obtain ⟨lo,hi⟩ := extremalRows hz half rows cover
  have mk (i u e : ℤ) (t : (q-p)*u-p*i=e) : q*u+p*(-i-u)=e := by linarith only [t]
  obtain ⟨la,lb,lrow,nA,pB⟩ := preparePair (A:=A) (B:=B) rows.positive rows.half rows.coprime
    ⟨lev,by omega⟩ lo (mk _ _ _ rows.lowerA) (mk _ _ _ rows.lowerB)
    (differentSlopes den (fun he => ab (Subtype.ext he)) rows.lowerA rows.lowerB) ⟨nz.1,nz.2.1⟩
  obtain ⟨lc,ld,urow,nC,pD⟩ := preparePair (A:=C) (B:=D) rows.positive rows.half rows.coprime
    ⟨by omega,lev'⟩ hi (mk _ _ _ rows.upperC) (mk _ _ _ rows.upperD)
    (differentSlopes den (fun he => cd (Subtype.ext he)) rows.upperC rows.upperD) nz.2.2
  let V : Chamber n := ⟨p,q,k,(firstLine A B).1,(lastLine A B).1,(firstLine C D).1,(lastLine C D).1,
    (firstLine A B).2,(lastLine A B).2,(firstLine C D).2,(lastLine C D).2,
    rows.positive,rows.half,rows.coprime,la,lb,lc,ld,lrow.first,lrow.last,urow.first,urow.last,
    lrow.bounds,urow.bounds,⟨nA,nC⟩,⟨pB,pD⟩⟩
  exact ⟨V,rfl,rfl,rfl,(sorting A B).1,(sorting C D).1⟩

def strictFour {n : ℤ} (V : Chamber n) (z : Point) : Prop :=
  (V.a:ℝ)*z.1+V.ua<z.2 ∧ (V.b:ℝ)*z.1+V.ub<z.2 ∧
  z.2<(V.c:ℝ)*z.1+V.uc ∧ z.2<(V.f:ℝ)*z.1+V.uf

theorem compatibleFour {n : ℕ} {p z : Point} {a b c d : indices n} {V : Chamber n}
    (lo : SamePair (V.a,V.ua) (V.b,V.ub) (lowerLine (labels p) a) (lowerLine (labels p) b))
    (hi : SamePair (V.c,V.uc) (V.f,V.uf) (upperLine (labels p) c) (upperLine (labels p) d)) :
    strictFour V z ↔ fourAt p z a b c d := by
  have affine (i u : ℤ) : CrossMidline.height z.1 u (-i)=((-i-u:ℤ):ℝ)*z.1+u := by
    unfold CrossMidline.height
    push_cast
    ring
  unfold fourAt strictFour
  simp only [affine]
  rcases lo with ⟨l,r⟩|⟨l,r⟩ <;> rcases hi with ⟨u,v⟩|⟨u,v⟩ <;>
    simp only [lowerLine,upperLine,Prod.mk.injEq] at l r u v <;>
    simp only [l.1,l.2,r.1,r.2,u.1,u.2,v.1,v.2] <;> tauto

end CrossPivot

end

section

open OMA.S_oeis_a337641
namespace CrossAssembly
open CrossRaw CrossChart CrossDomain CrossPivot CrossFour CrossOffset CrossCombined

theorem chooseChart {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (half : p.1<1/2) :
    Nonempty (Chart n p) := by
  obtain ⟨a,b,c,d,physical,cover,piv⟩ := regionWithPivot hp half
  exact ⟨⟨a,b,c,d,fun z => physical z.1 z.2,cover,piv⟩⟩

theorem upgrade {n : ℕ} {p : Point} (hp : p ∈ openRegions n) (half : p.1<1/2)
    (G : Chart n p) (dif : G.a ≠ G.b ∧ G.c ≠ G.d) {u v k : ℤ}
    (rows : Rows (indices n) (labels p) G.a G.b G.c G.d u v k)
    (nonzero : ∀ i, G.asFour.slope i ≠ 0) :
    ∃ V : Chamber n, ∀ z : Point, strictFour V z ↔ G.asFour.inside z := by
  have nz := And.intro (nonzero 0) (And.intro (nonzero 1) (And.intro (nonzero 2) (nonzero 3)))
  obtain ⟨V,_,_,_,lo,hi⟩ := chamberOfRows hp half rows G.cover dif.1 dif.2
    (by simpa [Chart.asFour,lowerLine,upperLine] using nz)
  exact ⟨V,fun z => (compatibleFour (z:=z) lo hi).trans (G.asFourCuts z).symm⟩

theorem pairedChambers {n : ℕ} {p : Point} (hn : 1≤n) (hp : p ∈ openRegions n)
    (pq : p ∈ quarter) (large : 7<sideCount n p) :
    ∃ V H : Chamber n, ∀ z : Point,
      (z ∈ connectedComponentIn (openRegions n) p ↔ strictFour V z ∧ strictFour H z.swap) := by
  obtain ⟨v⟩ := chooseChart hp pq.1.2
  obtain ⟨h⟩ := chooseChart (swapOpen hp) pq.2.2
  have eq := quarterRegion hn hp pq large v h
  obtain ⟨vf,hf⟩ := fullFaces hp large _ _ eq
  have vd := v.distinct (fun i => by obtain ⟨z,hz,_⟩ := vf i; exact ⟨z,hz⟩)
  have hd := h.distinct (fun i => by obtain ⟨z,hz,_⟩ := hf i; exact ⟨z.swap,hz⟩)
  obtain ⟨u₁,v₁,k₁,rv⟩ := v.pivot vd.1 vd.2
  obtain ⟨u₂,v₂,k₂,rh⟩ := h.pivot hd.1 hd.2
  have small : region v.asFour h.asFour ⊆ quarter := eq ▸ confined hn hp pq large
  obtain ⟨vn,hnz⟩ := activeSlopes hp eq small large
    (fun _ ht => noAxisInside vd.1 rv _ (fun z xl xr => (v.stripEquiv z xl xr).mpr) ht)
    (fun _ ht => noAxisInside hd.1 rh _ (fun z yl yr => (h.stripEquiv z yl yr).mpr) ht)
  obtain ⟨V,ve⟩ := upgrade hp pq.1.2 v vd rv vn
  obtain ⟨H,he⟩ := upgrade (swapOpen hp) pq.2.2 h hd rh hnz
  refine ⟨V,H,fun z => ?_⟩
  rw [eq,ve,he]
  rfl

end CrossAssembly

end

section

namespace CrossTipFaces

abbrev Pt := ℝ × ℝ

/-- Witnesses on both boundary rays of a lateral tip, when the two
slopes on those rays are oppositely signed and at least one in magnitude. -/
theorem conesAtTip {a b u v x y : ℝ} {l h : Pt}
    (slope : a ≤ -1 ∧ 1 ≤ b ∨ 1 ≤ a ∧ b ≤ -1)
    (tipL : y = a*x+u) (tipH : y = b*x+v)
    (onL : l.2 = a*l.1+u) (below : l.2 ≤ b*l.1+v)
    (onH : h.2 = b*h.1+v) (above : a*h.1+u ≤ h.2) :
    |h.1-x| ≤ h.2-y ∧ |l.1-x| ≤ y-l.2 := by
  have hl : 0 ≤ (b-a)*(l.1-x) := by nlinarith only [tipL,tipH,onL,below]
  have hh : 0 ≤ (b-a)*(h.1-x) := by nlinarith only [tipL,tipH,onH,above]
  rcases slope with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have pos : 0 < b-a := by linarith
    have dl := nonneg_of_mul_nonneg_right hl pos
    have dh := nonneg_of_mul_nonneg_right hh pos
    rw [abs_of_nonneg dl,abs_of_nonneg dh]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right hb dh,onH,tipH]
    · nlinarith only [mul_le_mul_of_nonneg_right ha dl,onL,tipL]
  · have neg : b-a < 0 := by linarith
    have dl : l.1-x ≤ 0 := by by_contra! p; exact (mul_neg_of_neg_of_pos neg p).not_ge hl
    have dh : h.1-x ≤ 0 := by by_contra! p; exact (mul_neg_of_neg_of_pos neg p).not_ge hh
    rw [abs_of_nonpos dl,abs_of_nonpos dh]
    constructor
    · nlinarith only [mul_le_mul_of_nonpos_right hb dh,onH,tipH]
    · nlinarith only [mul_le_mul_of_nonpos_right ha dl,onL,tipL]

/-- All other constraints hold strictly at relative-interior face
witnesses; this permits the weak displacement cone, including slopes ±1. -/
theorem strictAtTip {m c x y : ℝ} {h l : Pt} (slope : m ≤ -1 ∨ 1 ≤ m)
    (up : |h.1-x| ≤ h.2-y) (down : |l.1-x| ≤ y-l.2) :
    (m*h.2+c < h.1 ∧ m*l.2+c < l.1 → m*y+c < x) ∧
    (h.1 < m*h.2+c ∧ l.1 < m*l.2+c → x < m*y+c) := by
  have uh := abs_le.mp up
  have dl := abs_le.mp down
  have d₁ := (abs_nonneg _).trans up
  have d₂ := (abs_nonneg _).trans down
  rcases slope with hm | hm
  · have h₁ := mul_le_mul_of_nonneg_right hm d₁
    have h₂ := mul_le_mul_of_nonneg_right hm d₂
    constructor <;> rintro ⟨hi,lo⟩ <;>
      nlinarith only [hi,lo,h₁,h₂,uh.1,uh.2,dl.1,dl.2]
  · have h₁ := mul_le_mul_of_nonneg_right hm d₁
    have h₂ := mul_le_mul_of_nonneg_right hm d₂
    constructor <;> rintro ⟨hi,lo⟩ <;>
      nlinarith only [hi,lo,h₁,h₂,uh.1,uh.2,dl.1,dl.2]

end CrossTipFaces

end

section

namespace CrossTipFaces
open CrossOffset

/-- The lower negative, lower positive, upper negative and upper positive faces. -/
def OnFace {n} (V : Chamber n) (i : Fin 4) (x y : ℝ) : Prop :=
  ![y = V.a*x+V.ua, y = V.b*x+V.ub, y = V.c*x+V.uc, y = V.f*x+V.uf] i

def ClosedAt {n} (V : Chamber n) (x y : ℝ) : Prop :=
  V.a*x+V.ua ≤ y ∧ V.b*x+V.ub ≤ y ∧ y ≤ V.c*x+V.uc ∧ y ≤ V.f*x+V.uf

def InsideAt {n} (V : Chamber n) (x y : ℝ) : Prop :=
  V.a*x+V.ua < y ∧ V.b*x+V.ub < y ∧ y < V.c*x+V.uc ∧ y < V.f*x+V.uf

/-- Every face has a witness lying in the first closed chamber and strictly
inside the transposed second chamber. -/
def Faces {n m} (V : Chamber n) (H : Chamber m) : Prop :=
  ∀ i : Fin 4, ∃ x y : ℝ, OnFace V i x y ∧ ClosedAt V x y ∧ InsideAt H y x

private theorem at_tip {n} {H : Chamber n} {x y : ℝ} {lo hi : Pt}
    (cone : |hi.1-x| ≤ hi.2-y ∧ |lo.1-x| ≤ y-lo.2)
    (hh : InsideAt H hi.2 hi.1) (hl : InsideAt H lo.2 lo.1) : InsideAt H y x := by
  have neg (a : ℤ) (ha : a < 0) : (a:ℝ) ≤ -1 ∨ 1 ≤ (a:ℝ) :=
    Or.inl (by exact_mod_cast (show a ≤ -1 by omega))
  have pos (a : ℤ) (ha : 0 < a) : (a:ℝ) ≤ -1 ∨ 1 ≤ (a:ℝ) :=
    Or.inr (by exact_mod_cast (show 1 ≤ a by omega))
  exact ⟨(strictAtTip (neg H.a H.negative.1) cone.1 cone.2).1 ⟨hh.1,hl.1⟩,
    (strictAtTip (pos H.b H.positive.1) cone.1 cone.2).1 ⟨hh.2.1,hl.2.1⟩,
    (strictAtTip (neg H.c H.negative.2) cone.1 cone.2).2 ⟨hh.2.2.1,hl.2.2.1⟩,
    (strictAtTip (pos H.f H.positive.2) cone.1 cone.2).2 ⟨hh.2.2.2,hl.2.2.2⟩⟩

private theorem intercepts {a b u v : ℤ} (hne : a ≠ b) :
    let x := ((u:ℝ)-v)/((b:ℝ)-a)
    let y := ((b:ℝ)*u-a*v)/((b:ℝ)-a)
    y = a*x+u ∧ y = b*x+v := by
  dsimp
  have den : (b:ℝ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  constructor <;> field_simp [den] <;> ring

theorem tipsInside_of_faces {n m} {V : Chamber n} {H : Chamber m}
    (active : Faces V H) : V.TipsInside H := by
  have hn := V.negative
  have hp := V.positive
  have na : (V.a:ℝ) ≤ -1 := by exact_mod_cast (show V.a≤ -1 by omega)
  have nc : (V.c:ℝ) ≤ -1 := by exact_mod_cast (show V.c≤ -1 by omega)
  have pb : 1 ≤ (V.b:ℝ) := by exact_mod_cast (show 1≤ V.b by omega)
  have pf : 1 ≤ (V.f:ℝ) := by exact_mod_cast (show 1≤ V.f by omega)
  intro i
  cases i
  · obtain ⟨lx,ly,el,ls,lt⟩ := active 0
    obtain ⟨hx,hy,eh,hs,ht⟩ := active 3
    have meet := intercepts (u := V.ua) (v := V.uf) (show V.a ≠ V.f by omega)
    have cone := conesAtTip (l := (lx,ly)) (h := (hx,hy)) (Or.inl ⟨na,pf⟩) meet.1 meet.2
      el ls.2.2.2 eh hs.1
    simpa [InsideAt,Chamber.X,Chamber.Y,Chamber.S] using
      (at_tip (H := H) cone ht lt)
  · obtain ⟨lx,ly,el,ls,lt⟩ := active 1
    obtain ⟨hx,hy,eh,hs,ht⟩ := active 2
    have meet := intercepts (u := V.uc) (v := V.ub) (show V.c ≠ V.b by omega)
    have cone := conesAtTip (l := (lx,ly)) (h := (hx,hy)) (Or.inr ⟨pb,nc⟩) meet.2 meet.1
      el ls.2.2.1 eh hs.2.1
    simpa [InsideAt,Chamber.X,Chamber.Y,Chamber.S] using
      (at_tip (H := H) cone ht lt)

theorem mutualTips_of_faces {n m} {V : Chamber n} {H : Chamber m}
    (v : Faces V H) (h : Faces H V) : V.TipsInside H ∧ H.TipsInside V :=
  ⟨tipsInside_of_faces v,tipsInside_of_faces h⟩

end CrossTipFaces

end

section

namespace CrossOffset
namespace Pivot

private theorem splitWeight (j : ℤ) (v : Bool → ℤ) :
    |j| *v (direction j)=part true j*v true+part false j*v false := by
  by_cases h : 0<j
  · simp [direction,h,part,max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le),abs_of_pos h]
  · have h' : j≤0 := by omega
    simp [direction,h,part,max_eq_right h',max_eq_left (neg_nonneg.mpr h'),abs_of_nonpos h']

theorem massAbs (V H : Pivot) :
    V.mass H true+V.mass H false=|V.j H false|+|V.j H true| := by
  have h := splitWeight (V.j H false) (fun _ => 1)
  have k := splitWeight (V.j H true) (fun _ => 1)
  dsimp [mass]
  linarith only [h,k]

theorem masses (V H : Pivot) : 0≤V.mass H true ∧ 0≤V.mass H false := by
  simp [mass,part]
  omega

theorem massBalance (V H : Pivot) :
    V.mass H true-V.mass H false=H.q*V.A-V.d H*V.U := by
  have b := CrossTips.offsetBalance (q:=V.q) (s:=H.q) (k:=V.k) (r:=H.p)
    (a:=V.a) (b:=V.b) (A:=V.A) (U:=V.U) (SL:=V.S false) (SR:=V.S true)
    (YL:=V.Y false) (YR:=V.Y true) (by have := V.den; omega)
    (by simpa using V.ydet false) (by simpa using V.ydet true) V.row V.total
  change V.j H false+V.j H true=H.q*V.A-V.d H*V.U at b
  rw [← b]
  simp [mass,part]
  omega

theorem strictResidue {V H : Pivot} (vh : V.Margins H) (hv : H.Margins V) :
    0<V.U-V.mass H true*V.g H true-V.mass H false*V.g H false := by
  have margin (i : Bool) : |V.j H i| *(V.q*V.g H (direction (V.j H i)))+2*H.q≤V.S i := by
    have h := vh i
    by_cases z : V.j H i=0
    · simpa [z] using h
    · rw [← (selectedGap hv _ (targetZero vh hv i z)).1]
      exact h
  have r := CrossTips.positiveRemainder (by have := V.den; omega : 0<V.q)
    (by have := H.den; omega : 0<H.q) V.total (margin false) (margin true)
  rw [splitWeight,splitWeight] at r
  dsimp [mass]
  linarith only [r]

private theorem forceTwo {K s P M gp gm : ℤ} (hk : 0<K) (hs : 0<s)
    (hp : 0≤P) (hm : 0≤M) (ap : P=0 ∨ 2≤gp) (am : M=0 ∨ 2≤gm)
    (eq : K*s+P*gp+M*gm=s+2*(P+M)) : (P=0 ∨ gp=2) ∧ (M=0 ∨ gm=2) := by
  have p : 0≤P*(gp-2) := by rcases ap with h|h; simp [h]; exact mul_nonneg hp (by omega)
  have m : 0≤M*(gm-2) := by rcases am with h|h; simp [h]; exact mul_nonneg hm (by omega)
  have k := mul_nonneg (show 0≤K-1 by omega) hs.le
  have zp : P*(gp-2)=0 := by linarith only [eq,p,m,k]
  have zm : M*(gm-2)=0 := by linarith only [eq,p,m,k]
  simpa only [sub_eq_zero] using And.intro (mul_eq_zero.mp zp) (mul_eq_zero.mp zm)

structure Rigidity (V H : Pivot) : Prop where
  width : V.U=H.q+2*(|V.j H false|+|V.j H true|)
  near : |2*V.d H-H.q|=1
  target : ∀ i, V.j H i≠0 → H.S (direction (V.j H i))=2*V.q

theorem rigidity {V H : Pivot} (vh : V.Margins H) (hv : H.Margins V) : V.Rigidity H := by
  have cop := V.residueCoprime H (pairCoprime vh hv)
  obtain ⟨hp,hm⟩ := V.masses H
  have bal := V.massBalance H
  have rem := strictResidue vh hv
  have plus : V.mass H true=0 ∨ (2≤V.g H true ∧ V.d H*V.g H true=H.q*V.u H true-1) := by
    by_cases z : V.mass H true=0
    · exact Or.inl z
    · exact Or.inr (by simpa [sign] using (selectedGap hv true (massActive vh hv true z)).2)
  have minus : V.mass H false=0 ∨ (2≤V.g H false ∧ V.d H*V.g H false=H.q*V.u H false+1) := by
    by_cases z : V.mass H false=0
    · exact Or.inl z
    · exact Or.inr (by simpa [sign] using (selectedGap hv false (massActive vh hv false z)).2)
  obtain ⟨width,near,_⟩ := CrossFarey.widthFormula H.den cop hp hm bal plus minus rem V.small
  obtain ⟨K,hK,hU,_⟩ := CrossFarey.decompose (by have := H.den; omega) cop bal
    (plus.imp id And.right) (minus.imp id And.right) rem
  have two := forceTwo hK (by have := H.den; omega : 0<H.q) hp hm
    (plus.imp id And.left) (minus.imp id And.left) (hU.symm.trans width)
  refine ⟨by rwa [V.massAbs H] at width,near,?_⟩
  intro i use
  have eq := (selectedGap hv _ (targetZero vh hv i use)).1
  have active : V.mass H (direction (V.j H i))≠0 := by
    by_cases pos : 0<V.j H i
    · rw [show direction (V.j H i)=true by simp [direction,pos]]
      cases i <;> simp [mass,part] <;> omega
    · rw [show direction (V.j H i)=false by simp [direction,pos]]
      cases i <;> simp [mass,part] <;> omega
  have gtwo : V.g H (direction (V.j H i))=2 := by
    cases t : direction (V.j H i)
    · exact two.2.resolve_left (by rwa [t] at active)
    · exact two.1.resolve_left (by rwa [t] at active)
  rw [gtwo] at eq
  simpa [mul_comm] using eq

end Pivot
end CrossOffset

end

section

namespace CrossOffset
namespace Pivot

theorem reducedMargin {V H : Pivot} (vh : V.Margins H) (rig : V.Rigidity H) (i : Bool) :
    2*V.q*|V.j H i|+2*H.q ≤ V.S i := by
  have h := vh i
  by_cases z : V.j H i=0
  · simpa [z] using h
  · rw [rig.target i z] at h
    linarith only [h]

theorem denominatorLower {V H : Pivot} (vh : V.Margins H) (v : V.Rigidity H)
    (h : H.Rigidity V) : 5 ≤ V.q := by
  have left := reducedMargin vh v false
  have right := reducedMargin vh v true
  have tot := V.total
  rw [v.width] at tot
  have four : 4 ≤ V.q := by
    by_contra! bad
    have hh : 0<H.q := by have := H.den; omega
    have pos := mul_pos (show 0<4-V.q by omega) hh
    nlinarith only [left,right,tot,pos]
  have near := h.near
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at near
  omega

theorem bothNonzeroImpossible {V H : Pivot} (v : V.Rigidity H) (h : H.Rigidity V)
    (hq : 5 ≤ V.q) (hs : 5 ≤ H.q) (i t : Bool) (hi : V.j H i≠0) (ht : H.j V t≠0) : False := by
  let dir := direction (H.j V t)
  have target : V.S dir=2*H.q := h.target t ht
  have tot := V.total
  rw [v.width] at tot
  have spread := V.spreadAny (!dir) dir
  have both : V.S (!dir)+V.S dir=V.q*(H.q+2*(|V.j H false|+|V.j H true|)) := by
    cases dir <;> simp_all [add_comm]
  have J : 1 ≤ |V.j H false|+|V.j H true| := by
    have pos := abs_pos.mpr hi
    have := abs_nonneg (V.j H false)
    have := abs_nonneg (V.j H true)
    cases i <;> omega
  apply CrossFarey.excludeTwoOffsets hq hs J
  linarith only [spread,both,target]

theorem fullyAlignedImpossible {V H : Pivot} (hv : H.Margins V) (v : V.Rigidity H) (h : H.Rigidity V)
    (hq : 5 ≤ V.q) (hs : 5 ≤ H.q) (aligned : ∀ t,H.j V t=0) : False := by
  obtain ⟨dB,bB,eB⟩ := selectedGap hv false (aligned false)
  obtain ⟨dT,bT,_⟩ := selectedGap hv true (aligned true)
  have total := H.total
  rw [h.width,aligned false,aligned true,abs_zero,zero_add,mul_zero,add_zero,dB,dT] at total
  have sum : V.g H false+V.g H true=H.q := by
    apply mul_left_cancel₀ (show V.q≠0 by omega)
    linarith only [total]
  have align (i : Bool) : V.q*H.Y i=V.p*H.S i := by
    simpa [j,sub_eq_zero] using aligned i
  obtain ⟨aa,bb,cc,ff⟩ := CrossTips.alignedTipSlopes (p:=V.p) (q:=V.q) (s:=H.q) (l:=H.k)
    (e:=H.d V) (B:=V.g H false) (T:=V.g H true)
    (XB:=H.Y false) (XT:=H.Y true) (a:=H.a) (b:=H.b) (c:=H.c) (f:=H.f)
    (by omega) rfl (by rw [←dB]; exact align false) (by rw [←dT]; exact align true)
    (by rw [←dB]; exact H.ydet false) (by rw [←dT]; exact H.ydet true)
    (by rw [←dT]; exact H.yupper true) (by rw [←dB]; exact H.yupper false)
  obtain ⟨lo,hi⟩ := H.adjacent
  rw [aa,cc] at lo
  rw [bb,ff] at hi
  apply CrossExclusion.alignedImpossible hq hs (by omega : 0<V.g H false) (by omega : 0<V.g H true)
    sum v.near h.near
  · exact ⟨V.u H false,by simp [sign] at eB; linarith only [eB]⟩
  · simpa [abs_sub_comm] using hi
  · rw [show -(H.d V)*V.g H false-(-(V.q-H.d V)*V.g H true) =
        -(H.d V)*V.g H false+(V.q-H.d V)*V.g H true by ring] at lo
    exact lo

theorem noMutualMargins (V H : Pivot) (vh : V.Margins H) (hv : H.Margins V) : False := by
  have v := rigidity vh hv
  have h := rigidity hv vh
  have q := denominatorLower vh v h
  have s := denominatorLower hv h v
  by_cases av : ∀ i,V.j H i=0
  · exact fullyAlignedImpossible vh h v s q av
  by_cases ah : ∀ i,H.j V i=0
  · exact fullyAlignedImpossible hv v h q s ah
  push Not at av ah
  obtain ⟨i,hi⟩ := av
  obtain ⟨t,ht⟩ := ah
  exact bothNonzeroImpossible v h q s i t hi ht

end Pivot
end CrossOffset

end

section

namespace CrossOffset.Chamber

/-- Two quadrilateral chambers from the integer endpoint rows cannot both
contain the two transverse tips of the other chamber strictly. -/
theorem noMutualTips {n m : ℤ} (V : Chamber n) (H : Chamber m)
    (vh : V.TipsInside H) (hv : H.TipsInside V) : False :=
  V.pivot.noMutualMargins H.pivot (margins vh) (margins hv)

end CrossOffset.Chamber

end

section

namespace CrossTipFaces
open CrossOffset CrossFour OMA.S_oeis_a337641

/-- The sorted rows of a chamber, with the two lower supports indexed first. -/
def asFour {n} (V : Chamber n) : Four :=
  ⟨![V.a,V.b,V.c,V.f],![V.ua,V.ub,V.uc,V.uf]⟩

theorem inside_coords {n} (V : Chamber n) (z : Point) :
    (asFour V).inside z ↔ InsideAt V z.1 z.2 := by
  constructor
  · intro h
    exact ⟨sub_pos.mp (h 0),sub_pos.mp (h 1),sub_pos.mp (h 2),sub_pos.mp (h 3)⟩
  · intro h i
    fin_cases i
    · exact sub_pos.mpr h.1
    · exact sub_pos.mpr h.2.1
    · exact sub_pos.mpr h.2.2.1
    · exact sub_pos.mpr h.2.2.2

theorem inside_asFour {n} (V : Chamber n) (z : Point) :
    (asFour V).inside z ↔ CrossPivot.strictFour V z := inside_coords V z

private theorem conditions_of_face {n} {V : Chamber n} {i : Fin 4} {z : Point}
    (h : (asFour V).face i z) : OnFace V i z.1 z.2 ∧ ClosedAt V z.1 z.2 := by
  have eq := ((asFour V).line_of_zero i z).mp h.1
  have nonneg (j : Fin 4) : 0 ≤ (asFour V).gap j z := by
    by_cases hj : j=i
    · rw [hj,h.1]
    · exact (h.2 j hj).le
  refine ⟨?_,sub_nonneg.mp (nonneg 0),sub_nonneg.mp (nonneg 1),
    sub_nonneg.mp (nonneg 2),sub_nonneg.mp (nonneg 3)⟩
  fin_cases i <;> exact eq

/-- The eight relative-interior face witnesses supplied by the polygon
bound force the two strict mutual tip containments. -/
theorem mutualTips_of_fullFaces {n m} (V : Chamber n) (H : Chamber m)
    (witnesses :
      (∀ i, ∃ z : Point, (asFour V).face i z ∧ (asFour H).inside z.swap) ∧
      (∀ i, ∃ z : Point, (asFour H).face i z.swap ∧ (asFour V).inside z)) :
    V.TipsInside H ∧ H.TipsInside V := by
  apply mutualTips_of_faces
  · intro i
    obtain ⟨z,face,inside⟩ := witnesses.1 i
    obtain ⟨on,closed⟩ := conditions_of_face face
    exact ⟨z.1,z.2,on,closed,(inside_coords H z.swap).mp inside⟩
  · intro i
    obtain ⟨z,face,inside⟩ := witnesses.2 i
    obtain ⟨on,closed⟩ := conditions_of_face face
    exact ⟨z.2,z.1,on,closed,(inside_coords V z).mp inside⟩

theorem sideCount_of_chambers {k : ℕ} {n m} {p : Point} (hp : p ∈ openRegions k)
    (V : Chamber n) (H : Chamber m)
    (eq : connectedComponentIn (openRegions k) p = region (asFour V) (asFour H)) :
    sideCount k p ≤ 7 := by
  by_contra! large
  obtain ⟨vh,hv⟩ := mutualTips_of_fullFaces V H (fullFaces hp large _ _ eq)
  exact V.noMutualTips H vh hv

end CrossTipFaces

end

section

open OMA.S_oeis_a337641
namespace CrossZero
open CrossCount CrossCells CrossMidlineBound
open CrossWitness (affineValue)

noncomputable def orient (h : ℝ) : ℝ := if 0<h then 1 else -1

theorem oriented (h x : ℝ) (nh : h ≠ 0) : 0 ≤ orient h*x ↔ 0 ≤ h*x := by
  unfold orient
  split_ifs with pos
  · simp [mul_nonneg_iff_of_pos_left pos]
  · have neg : h<0 := lt_of_le_of_ne (le_of_not_gt pos) nh
    simp only [neg_one_mul,neg_nonneg]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos neg.le,fun hx => by by_contra! bad; exact (not_lt_of_ge hx) (mul_neg_of_neg_of_pos neg bad)⟩

theorem bound {p : Point} (hp : p ∈ openRegions 0) : sideCount 0 p ≤ 6 := by
  let a := orient (p.2-p.1)
  let b := orient (p.1+p.2-1)
  let f : Fin 6 → Point →ₗ[ℝ] ℝ := ![lin 1 0, lin (-1) 0, lin 0 1, lin 0 (-1),
    a • lin (-1) 1,b • lin 1 1]
  let c : Fin 6 → ℝ := ![0,-1,0,-1,0,b]
  let zero : Endpoint 0 := ⟨0,by norm_num⟩
  let one : Endpoint 0 := ⟨1,by norm_num⟩
  have na := miss hp zero one false
  have nb := miss hp one zero false
  simp [zero,one,affineValue] at na nb
  have ha : p.2-p.1 ≠ 0 := by intro h; apply na; linarith
  have hb : p.1+p.2-1 ≠ 0 := by intro h; apply nb; linarith
  have da (z : Point) := oriented (p.2-p.1) (z.2-z.1) ha
  have db (z : Point) := oriented (p.1+p.2-1) (z.1+z.2-1) hb
  have half (z : Point) : z ∈ poly f c ↔
      (0≤z.1 ∧ z.1≤1 ∧ 0≤z.2 ∧ z.2≤1) ∧
      (0≤(p.2-p.1)*(z.2-z.1) ∧ 0≤(p.1+p.2-1)*(z.1+z.2-1)) := by
    change (∀ i, c i ≤ f i z) ↔ _
    rw [← da,← db]
    change _ ↔ _ ∧ (0≤a*(z.2-z.1) ∧ 0≤b*(z.1+z.2-1))
    simp [f,c,Fin.forall_fin_succ,smul_eq_mul]
    constructor
    · rintro ⟨l,r,t,u,v,w⟩
      refine ⟨⟨l,by linarith,t,by linarith⟩,?_,?_⟩ <;> linarith only [v,w]
    · rintro ⟨⟨l,r,t,u⟩,v,w⟩
      refine ⟨l,by linarith,t,by linarith,?_,?_⟩ <;> linarith only [v,w]
  have cell : closedCell 0 p = poly f c := by
    ext z
    rw [half]
    constructor
    · intro h
      have v := h.2 zero one false
      have w := h.2 one zero false
      simp [zero,one,affineValue] at v w
      refine ⟨⟨h.1.1.1,h.1.2.1,h.1.1.2,h.1.2.2⟩,?_,?_⟩ <;> linarith only [v,w]
    · rintro ⟨⟨l,r,t,u⟩,v,w⟩
      refine ⟨⟨⟨l,t⟩,r,u⟩,?_⟩
      rintro ⟨i,hi⟩ ⟨j,hj⟩ flip
      have ei : 0 ≤ i ∧ i ≤ 1 := by exact_mod_cast (by simpa using hi : (0:ℝ) ≤ i ∧ (i:ℝ) ≤ 1)
      have ej : 0 ≤ j ∧ j ≤ 1 := by exact_mod_cast (by simpa using hj : (0:ℝ) ≤ j ∧ (j:ℝ) ≤ 1)
      obtain ⟨px,pr,py,pt⟩ := hp.1
      obtain ⟨il,ir⟩ := ei; obtain ⟨jl,jr⟩ := ej; interval_cases i <;> interval_cases j <;> cases flip <;>
        simp [affineValue] <;> nlinarith only [v,w,mul_nonneg px.le l,mul_nonneg py.le t,
          mul_nonneg (sub_nonneg.mpr pr.le) (sub_nonneg.mpr r),
          mul_nonneg (sub_nonneg.mpr pt.le) (sub_nonneg.mpr u)]
  have lines : ∀ i, ∃ m k : ℝ,
      (∀ z, f i z=c i → z.2=m*z.1+k) ∨ (∀ z, f i z=c i → z.1=m*z.2+k) := by
    intro i
    fin_cases i
    · exact ⟨0,0,Or.inr (by simp [f,c])⟩
    · refine ⟨0,1,Or.inr ?_⟩; simp [f,c]
    · exact ⟨0,0,Or.inl (by simp [f,c])⟩
    · refine ⟨0,1,Or.inl ?_⟩; simp [f,c]
    · refine ⟨1,0,Or.inl ?_⟩
      intro z hz
      simp [f,c,a,orient] at hz
      split_ifs at hz <;> simp_all <;> linarith
    · refine ⟨-1,1,Or.inl ?_⟩
      intro z hz
      simp [f,c,b,orient,smul_eq_mul] at hz
      split_ifs at hz <;> simp_all <;> linarith
  unfold sideCount
  rw [closureEq hp,cell]
  simpa using polygonBound f c lines

end CrossZero

end

section

namespace CrossTipFaces
open OMA.S_oeis_a337641 CrossReflect CrossDomain

/-- Reduce the geometric upper bound to the open lower-left quarter and positive grid size. -/
theorem quarterReduction {n : ℕ}
    (quarterBound : 1 ≤ n → ∀ q : Point, q ∈ openRegions n → q ∈ quarter → sideCount n q ≤ 7)
    {p : Point} (hp : p ∈ openRegions n) : sideCount n p ≤ 7 := by
  by_cases hn : 1 ≤ n
  · have left (q : Point) (hq : q ∈ openRegions n) (hx : q.1 < 1/2) :
        sideCount n q ≤ 7 := by
      rcases lt_trichotomy q.2 (1/2) with hy | hy | hy
      · exact quarterBound hn q hq ⟨⟨hq.1.1,hx⟩,hq.1.2.2.1,hy⟩
      · exact eitherMidline hn hq (Or.inr hy)
      · rw [← reflectSideCount hq]
        apply quarterBound hn _ (reflectOpen hq)
        change (0 < q.1 ∧ q.1 < 1/2) ∧ 0 < 1-q.2 ∧ 1-q.2 < 1/2
        exact ⟨⟨hq.1.1,hx⟩,by linarith [hq.1.2.2.2],by linarith⟩
    rcases lt_trichotomy p.1 (1/2) with hx | hx | hx
    · exact left p hp hx
    · exact eitherMidline hn hp (Or.inl hx)
    · have hs := CrossCombined.swapOpen hp
      have hr := reflectOpen hs
      rw [← CrossSymmetry.swapSideCount hp,← reflectSideCount hs,← CrossSymmetry.swapSideCount hr]
      apply left _ (CrossCombined.swapOpen hr)
      change 1-p.1 < 1/2
      linarith
  · have z : n=0 := by omega
    subst n
    exact (CrossZero.bound hp).trans (by norm_num)

end CrossTipFaces

end

section

namespace CrossWitness
open OMA.S_oeis_a337641

theorem cutAtEndpoint (u v : ℤ) (hu : -9 ≤ u ∧ u ≤ 10) (hv : -9 ≤ v ∧ v ≤ 10)
    (f : Bool) {x y z : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (realVertices : Set (ℝ × ℝ)))
    (hy : y ∈ convexHull ℝ (realVertices : Set (ℝ × ℝ)))
    (hz : z ∈ openSegment ℝ x y) (zero : affineValue u v f z = 0) :
    affineValue u v f x = 0 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  rw [affineMix _ _ _ _ _ _ _ hab] at zero
  have px := hullWeakSide u v hu hv f hx
  have py := hullWeakSide u v hu hv f hy
  change 0 ≤ affineValue u v f (coordinates sample) * affineValue u v f x at px
  change 0 ≤ affineValue u v f (coordinates sample) * affineValue u v f y at py
  have eq : affineValue u v f (coordinates sample) * affineValue u v f x = 0 := by
    by_contra! hn
    nlinarith only [mul_pos ha (lt_of_le_of_ne px (Ne.symm hn)),mul_nonneg hb.le py,
      congrArg (fun t : ℝ => affineValue u v f (coordinates sample)*t) zero]
  exact (mul_eq_zero.mp eq).resolve_left (sampleMissesCut u v hu hv f)

theorem exampleSeven : sideCount 9 (coordinates sample) = 7 := by
  apply Eq.trans (b := (realVertices.card : ℕ∞)) _ (by rw [realVertices_card]; rfl)
  apply CrossDrawing.sideCount_eq_vertices _ _ _ closureEqHull
  intro z hz
  have index : ∃ i : Fin 7, z = corner i.val := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    simp [vertices] at hp
    rcases hp with h|h|h|h|h|h|h <;> subst p
    first | exact ⟨0,rfl⟩
    first | exact ⟨1,rfl⟩
    first | exact ⟨2,rfl⟩
    first | exact ⟨3,rfl⟩
    first | exact ⟨4,rfl⟩
    first | exact ⟨5,rfl⟩
    exact ⟨6,rfl⟩
  obtain ⟨i,rfl⟩ := index
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull _ _ hz,?_⟩
  intro x hx y hy hseg
  have transfer (k : Fin 7) (hk : edgeValue k.val (corner i.val) = 0) : edgeValue k.val x = 0 := by
    fin_cases k <;> apply cutAtEndpoint _ _ (by decide) (by decide) _ hx hy hseg hk
  apply adjacentEdgesMeet i x
  · exact transfer ⟨_,Nat.mod_lt _ (by decide)⟩ (cornerOnBothEdges i).1
  · exact transfer i (cornerOnBothEdges i).2

end CrossWitness

end

section

open OMA.S_oeis_a337641

theorem OMA.S_oeis_a337641.main :
    (∀ n : ℕ, ∀ p ∈ openRegions n, sideCount n p ≤ 7) ∧
      (∃ n : ℕ, ∃ p ∈ openRegions n, sideCount n p = 7) := by
  constructor
  · intro n p hp
    apply CrossTipFaces.quarterReduction _ hp
    intro hn q hq quarter
    by_contra! large
    obtain ⟨V,H,pair⟩ := CrossAssembly.pairedChambers hn hq quarter large
    apply (not_le_of_gt large) (CrossTipFaces.sideCount_of_chambers hq V H ?_)
    ext z
    rw [pair]
    change _ ↔ (CrossTipFaces.asFour V).inside z ∧ (CrossTipFaces.asFour H).inside z.swap
    rw [CrossTipFaces.inside_asFour,CrossTipFaces.inside_asFour]
  · exact ⟨9,CrossWitness.coordinates CrossWitness.sample,CrossWitness.sampleInRegion,CrossWitness.exampleSeven⟩

end
