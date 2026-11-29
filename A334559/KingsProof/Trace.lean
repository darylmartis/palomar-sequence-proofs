module

public import KingsProof.Game

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

/-- All positions, birth coordinates, sweep numbers, and cursor coordinates are one-based. -/
abbrev Point := ℤ × ℤ

structure Capture where
  source : Point
  dest : Point
  victim : Point

def inBoard (n r c : ℤ) : Bool := decide (1 ≤ r ∧ r ≤ n ∧ 1 ≤ c ∧ c ≤ n)

def before (s r c t i j : ℤ) : Bool := decide (s < t ∨ s = t ∧ (r < i ∨ r = i ∧ c < j))

def downRight (n r c : ℤ) : Bool :=
  decide (r < n ∧ c < n ∧ ((c < r ∧ c % 2 = 1) ∨ (r % 2 = 1 ∧ r ≤ c)))

def rightEdge (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 1 < n ∧ c = n)

def penultimateEdge (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r + 1 = n ∧ c = n)

def bottomRight (n r c : ℤ) : Bool :=
  decide (r = n ∧ c % 4 = 1 ∧ c < n ∧ (n % 2 = 1 ∨ c + 1 < n))

def bottomLeft (n r c : ℤ) : Bool :=
  decide (r = n ∧ c % 4 = 3 ∧ (n % 2 = 1 ∨ c + 1 < n))

def bottomCorner (n r c : ℤ) : Bool :=
  decide (r = n ∧ c = n ∧ n % 4 = 1)

def vertical (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ c % 2 = 1 ∧ c ≤ r ∧ (r + 2 < n ∨ (c % 4 = 3 ∧ c + 2 < n)))

def bottomVertical (n r c : ℤ) : Bool :=
  decide (r + 2 = n ∧ n % 2 = 1 ∧ c % 2 = 1 ∧ c ≤ r ∧ (c % 4 = 1 ∨ c + 2 = n))

def horizontal (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ r < c ∧ c % 2 = 0 ∧ c + 2 < n)

def horizontalEnd (n r c : ℤ) : Bool :=
  decide (r % 2 = 1 ∧ r + 2 ≤ n ∧ r < c ∧ c % 2 = 0 ∧ c + 2 = n)

def oddReturn (n r c : ℤ) : Bool :=
  decide (n % 2 = 1 ∧ r % 2 = 1 ∧ r + 2 < n ∧ c = n)

def oddFinish (n r c : ℤ) : Bool :=
  decide (n % 2 = 1 ∧ r + 2 = n ∧ c = n)

def penultimateUp (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r + 1 = n ∧ c % 4 = 3 ∧ c + 3 < n)

def penultimateRight (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 1 = n ∧ c + 3 = n)

def penultimateReturn (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 1 = n ∧ c + 1 = n)

def penultimateLeft (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r + 1 = n ∧ c + 1 = n)

def bottomUp (n r c : ℤ) : Bool :=
  decide (n % 2 = 0 ∧ r = n ∧ c % 4 = 3 ∧ c + 2 < n)

def bottomAdvance (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r = n ∧ c + 3 = n)

def evenFinishFour (n r c : ℤ) : Bool :=
  decide (n % 4 = 0 ∧ r + 3 = n ∧ c + 3 = n)

def evenFinishTwo (n r c : ℤ) : Bool :=
  decide (n % 4 = 2 ∧ r + 3 = n ∧ c + 3 = n)

def capture (n s r c : ℤ) : Option Capture :=
    if s = 1 ∧ downRight n r c then some ⟨(r, c), (r + 1, c + 1), (r + 1, c + 1)⟩ else
    if s = 1 ∧ rightEdge n r c then some ⟨(r, c), (r + 1, c), (r, c - 1)⟩ else
    if s = 1 ∧ penultimateEdge n r c then some ⟨(r, c), (r + 1, c - 1), (r + 1, c - 1)⟩ else
    if s = 1 ∧ bottomRight n r c then some ⟨(r, c), (r, c + 1), (r - 1, c)⟩ else
    if s = 1 ∧ bottomLeft n r c then some ⟨(r, c), (r, c - 1), (r, c - 2)⟩ else
    if s = 1 ∧ bottomCorner n r c then some ⟨(r, c), (r, c - 1), (r - 1, c - 2)⟩ else
    if s = 2 ∧ vertical n r c then some ⟨(r + 1, c + 1), (r + 2, c + 1), (r + 1, c)⟩ else
    if s = 2 ∧ bottomVertical n r c then some ⟨(r + 1, c + 1), (r + 2, c + 1), (r + 2, c + 2)⟩ else
    if s = 2 ∧ horizontal n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 1)⟩ else
    if s = 2 ∧ horizontalEnd n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 2)⟩ else
    if s = 2 ∧ oddReturn n r c then some ⟨(r + 1, c), (r + 1, c - 1), (r, c - 3)⟩ else
    if s = 2 ∧ oddFinish n r c then some ⟨(r + 1, c), (r + 2, c - 1), (r, c - 2)⟩ else
    if s = 2 ∧ penultimateUp n r c then some ⟨(r + 1, c + 1), (r, c + 1), (r - 2, c)⟩ else
    if s = 2 ∧ penultimateRight n r c then some ⟨(r + 1, c + 1), (r + 1, c + 2), (r, c + 3)⟩ else
    if s = 2 ∧ penultimateReturn n r c then some ⟨(r + 1, c + 1), (r + 1, c), (r, c - 2)⟩ else
    if s = 2 ∧ penultimateLeft n r c then some ⟨(r + 1, c + 1), (r + 1, c), (r, c + 1)⟩ else
    if s = 2 ∧ bottomUp n r c then some ⟨(r, c - 1), (r - 1, c - 1), (r - 3, c - 2)⟩ else
    if s = 2 ∧ bottomAdvance n r c then some ⟨(r, c + 1), (r, c + 2), (r - 1, c + 2)⟩ else
    if s = 3 ∧ evenFinishFour n r c then some ⟨(r + 2, c + 1), (r + 3, c + 2), (r + 3, c)⟩ else
    if s = 3 ∧ evenFinishTwo n r c then some ⟨(r + 2, c + 1), (r + 3, c + 2), (r + 2, c + 2)⟩ else
    none

/-- The king born at (r,c) was taken before the indicated turn. Inverting each branch only requires translating by its fixed victim offset. -/
def dead (n t i j r c : ℤ) : Bool :=
  (inBoard n (r - 1) (c - 1) && downRight n (r - 1) (c - 1) && before 1 (r - 1) (c - 1) t i j) ||
  (inBoard n r (c + 1) && rightEdge n r (c + 1) && before 1 r (c + 1) t i j) ||
  (inBoard n (r - 1) (c + 1) && penultimateEdge n (r - 1) (c + 1) && before 1 (r - 1) (c + 1) t i j) ||
  (inBoard n (r + 1) c && bottomRight n (r + 1) c && before 1 (r + 1) c t i j) ||
  (inBoard n r (c + 2) && bottomLeft n r (c + 2) && before 1 r (c + 2) t i j) ||
  (inBoard n (r + 1) (c + 2) && bottomCorner n (r + 1) (c + 2) && before 1 (r + 1) (c + 2) t i j) ||
  (inBoard n (r - 1) c && vertical n (r - 1) c && before 2 (r - 1) c t i j) ||
  (inBoard n (r - 2) (c - 2) && bottomVertical n (r - 2) (c - 2) && before 2 (r - 2) (c - 2) t i j) ||
  (inBoard n r (c - 1) && horizontal n r (c - 1) && before 2 r (c - 1) t i j) ||
  (inBoard n r (c - 2) && horizontalEnd n r (c - 2) && before 2 r (c - 2) t i j) ||
  (inBoard n r (c + 3) && oddReturn n r (c + 3) && before 2 r (c + 3) t i j) ||
  (inBoard n r (c + 2) && oddFinish n r (c + 2) && before 2 r (c + 2) t i j) ||
  (inBoard n (r + 2) c && penultimateUp n (r + 2) c && before 2 (r + 2) c t i j) ||
  (inBoard n r (c - 3) && penultimateRight n r (c - 3) && before 2 r (c - 3) t i j) ||
  (inBoard n r (c + 2) && penultimateReturn n r (c + 2) && before 2 r (c + 2) t i j) ||
  (inBoard n r (c - 1) && penultimateLeft n r (c - 1) && before 2 r (c - 1) t i j) ||
  (inBoard n (r + 3) (c + 2) && bottomUp n (r + 3) (c + 2) && before 2 (r + 3) (c + 2) t i j) ||
  (inBoard n (r + 1) (c - 2) && bottomAdvance n (r + 1) (c - 2) && before 2 (r + 1) (c - 2) t i j) ||
  (inBoard n (r - 3) c && evenFinishFour n (r - 3) c && before 3 (r - 3) c t i j) ||
  (inBoard n (r - 2) (c - 2) && evenFinishTwo n (r - 2) (c - 2) && before 3 (r - 2) (c - 2) t i j)

/-- Most recent landing square before turn (t,i,j), or its original square. -/
def landing (n t i j r c : ℤ) : Point :=
    if evenFinishTwo n r c ∧ before 3 r c t i j then (r + 3, c + 2) else
    if evenFinishFour n r c ∧ before 3 r c t i j then (r + 3, c + 2) else
    if bottomAdvance n r c ∧ before 2 r c t i j then (r, c + 2) else
    if bottomUp n r c ∧ before 2 r c t i j then (r - 1, c - 1) else
    if penultimateLeft n r c ∧ before 2 r c t i j then (r + 1, c) else
    if penultimateReturn n r c ∧ before 2 r c t i j then (r + 1, c) else
    if penultimateRight n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if penultimateUp n r c ∧ before 2 r c t i j then (r, c + 1) else
    if oddFinish n r c ∧ before 2 r c t i j then (r + 2, c - 1) else
    if oddReturn n r c ∧ before 2 r c t i j then (r + 1, c - 1) else
    if horizontalEnd n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if horizontal n r c ∧ before 2 r c t i j then (r + 1, c + 2) else
    if bottomVertical n r c ∧ before 2 r c t i j then (r + 2, c + 1) else
    if vertical n r c ∧ before 2 r c t i j then (r + 2, c + 1) else
    if bottomCorner n r c ∧ before 1 r c t i j then (r, c - 1) else
    if bottomLeft n r c ∧ before 1 r c t i j then (r, c - 1) else
    if bottomRight n r c ∧ before 1 r c t i j then (r, c + 1) else
    if penultimateEdge n r c ∧ before 1 r c t i j then (r + 1, c - 1) else
    if rightEdge n r c ∧ before 1 r c t i j then (r + 1, c) else
    if downRight n r c ∧ before 1 r c t i j then (r + 1, c + 1) else
    (r,c)

/-- Position just before turn (t,i,j). -/
def position (n t i j r c : ℤ) : Option Point :=
  if dead n t i j r c then none else some (landing n t i j r c)

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def onI (n r c : ℤ) : Prop := 1 ≤ r ∧ r ≤ n ∧ 1 ≤ c ∧ c ≤ n

def lexI (u v : Point) : Prop := u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2

def touch (a b : Option Point) : Prop :=
  match a, b with
  | some p, some q => |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1
  | _, _ => False

def adjacent (n s r c x y : ℤ) : Prop :=
  (x,y) ≠ (r,c) ∧ touch (position n s r c r c) (position n s r c x y)

def W (n : ℤ) : Point :=
  if n % 2 = 1 then (n-2,n) else if n % 4 = 2 then (n,n-3) else (n,n-5)

def InitClaim : Prop := ∀ n x y : ℤ, 5 ≤ n → onI n x y →
  position n 1 1 1 x y = some (x,y)

def RowClaim : Prop := ∀ n s r x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → 1 ≤ r → r ≤ n → onI n x y →
  position n s r (n+1) x y = position n s (r+1) 1 x y

def SweepClaim : Prop := ∀ n s x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → onI n x y →
  position n s (n+1) 1 x y = position n (s+1) 1 1 x y

def MoveClaim : Prop := ∀ n s r c x y : ℤ, 5 ≤ n → 1 ≤ s → s ≤ 3 → onI n r c → onI n x y →
  match capture n s r c with
  | none => ¬ adjacent n s r c x y ∧ position n s r (c+1) x y = position n s r c x y
  | some e =>
    onI n e.victim.1 e.victim.2 ∧ e.victim ≠ (r,c) ∧
    position n s r c r c = some e.source ∧ position n s r c e.victim.1 e.victim.2 = some e.dest ∧
    touch (some e.source) (some e.dest) ∧ (adjacent n s r c x y → lexI (x,y) e.victim) ∧
    position n s r (c+1) x y =
      if (x,y) = e.victim then none else if (x,y) = (r,c) then some e.dest else position n s r c x y

def SeparatedClaim : Prop := ∀ n r c x y : ℤ, 5 ≤ n → onI n r c → onI n x y →
  (x,y) ≠ (r,c) → ¬ touch (position n 4 1 1 r c) (position n 4 1 1 x y)

def WinnerClaim : Prop := ∀ n x y : ℤ, 5 ≤ n → onI n x y →
  (position n 4 1 1 (W n).1 (W n).2).isSome = true ∧
  ((position n 4 1 1 x y).isSome = true → lexI (x,y) (W n))

end OMA.Kings.Trace
