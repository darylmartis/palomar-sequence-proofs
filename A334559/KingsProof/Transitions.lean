module

public import KingsProof.Trace

@[expose] public section

/- Adapted from the Left to Solve proof in PR #80048 and statement in PR #70770. See formalization.yaml for authorship and source revisions. -/

namespace OMA.Kings.Trace

theorem ue_pattern0 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : downRight n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), (c + 1)),((r + 1), (c + 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), (c + 1)) := by
  have h := hg
  simp only [downRight, inBoard, decide_eq_true_eq] at h _hon
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h1, h2, h3, h4, h5]

theorem ue_pattern1 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : rightEdge n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), c),(r, (c - 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [rightEdge, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h2, h3, h4, h5]

theorem ue_pattern2 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateEdge n r c = true) :
    capture n 1 r c = some ⟨(r, c),((r + 1), (c - 1)),((r + 1), (c - 1))⟩ ∧
    landing n 1 r (c+1) r c = ((r + 1), (c - 1)) := by
  have h := hg
  simp only [penultimateEdge, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h3, h4, h5]

theorem ue_pattern3 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomRight n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c + 1)),((r - 1), c)⟩ ∧
    landing n 1 r (c+1) r c = (r, (c + 1)) := by
  have h := hg
  simp only [bottomRight, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h4, h5]

theorem ue_pattern4 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomLeft n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c - 1)),(r, (c - 2))⟩ ∧
    landing n 1 r (c+1) r c = (r, (c - 1)) := by
  have h := hg
  simp only [bottomLeft, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h5 : bottomCorner n r c = false := by
    simp only [bottomCorner, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h3, h5]

theorem ue_pattern5 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomCorner n r c = true) :
    capture n 1 r c = some ⟨(r, c),(r, (c - 1)),((r - 1), (c - 2))⟩ ∧
    landing n 1 r (c+1) r c = (r, (c - 1)) := by
  have h := hg
  simp only [bottomCorner, inBoard, decide_eq_true_eq] at h _hon
  have h0 : downRight n r c = false := by
    simp only [downRight, decide_eq_false_iff_not]
    omega
  have h1 : rightEdge n r c = false := by
    simp only [rightEdge, decide_eq_false_iff_not]
    omega
  have h2 : penultimateEdge n r c = false := by
    simp only [penultimateEdge, decide_eq_false_iff_not]
    omega
  have h3 : bottomRight n r c = false := by
    simp only [bottomRight, decide_eq_false_iff_not]
    omega
  have h4 : bottomLeft n r c = false := by
    simp only [bottomLeft, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h0, h1, h2, h3, h4]

theorem ue_pattern6 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : vertical n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 2), (c + 1)),((r + 1), c)⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c + 1)) := by
  have h := hg
  simp only [vertical, inBoard, decide_eq_true_eq] at h _hon
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern7 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomVertical n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 2), (c + 1)),((r + 2), (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c + 1)) := by
  have h := hg
  simp only [bottomVertical, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern8 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : horizontal n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 1))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [horizontal, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern9 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : horizontalEnd n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [horizontalEnd, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h10, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern10 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : oddReturn n r c = true) :
    capture n 2 r c = some ⟨((r + 1), c),((r + 1), (c - 1)),(r, (c - 3))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c - 1)) := by
  have h := hg
  simp only [oddReturn, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17]

theorem ue_pattern11 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : oddFinish n r c = true) :
    capture n 2 r c = some ⟨((r + 1), c),((r + 2), (c - 1)),(r, (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 2), (c - 1)) := by
  have h := hg
  simp only [oddFinish, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17]

theorem ue_pattern12 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateUp n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),(r, (c + 1)),((r - 2), c)⟩ ∧
    landing n 2 r (c+1) r c = (r, (c + 1)) := by
  have h := hg
  simp only [penultimateUp, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h13, h14, h15, h16, h17]

theorem ue_pattern13 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateRight n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), (c + 2)),(r, (c + 3))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), (c + 2)) := by
  have h := hg
  simp only [penultimateRight, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h14, h15, h16, h17]

theorem ue_pattern14 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateReturn n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), c),(r, (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [penultimateReturn, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h15, h16, h17]

theorem ue_pattern15 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : penultimateLeft n r c = true) :
    capture n 2 r c = some ⟨((r + 1), (c + 1)),((r + 1), c),(r, (c + 1))⟩ ∧
    landing n 2 r (c+1) r c = ((r + 1), c) := by
  have h := hg
  simp only [penultimateLeft, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16, h17]

theorem ue_pattern16 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomUp n r c = true) :
    capture n 2 r c = some ⟨(r, (c - 1)),((r - 1), (c - 1)),((r - 3), (c - 2))⟩ ∧
    landing n 2 r (c+1) r c = ((r - 1), (c - 1)) := by
  have h := hg
  simp only [bottomUp, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h17 : bottomAdvance n r c = false := by
    simp only [bottomAdvance, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17]

theorem ue_pattern17 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : bottomAdvance n r c = true) :
    capture n 2 r c = some ⟨(r, (c + 1)),(r, (c + 2)),((r - 1), (c + 2))⟩ ∧
    landing n 2 r (c+1) r c = (r, (c + 2)) := by
  have h := hg
  simp only [bottomAdvance, inBoard, decide_eq_true_eq] at h _hon
  have h6 : vertical n r c = false := by
    simp only [vertical, decide_eq_false_iff_not]
    omega
  have h7 : bottomVertical n r c = false := by
    simp only [bottomVertical, decide_eq_false_iff_not]
    omega
  have h8 : horizontal n r c = false := by
    simp only [horizontal, decide_eq_false_iff_not]
    omega
  have h9 : horizontalEnd n r c = false := by
    simp only [horizontalEnd, decide_eq_false_iff_not]
    omega
  have h10 : oddReturn n r c = false := by
    simp only [oddReturn, decide_eq_false_iff_not]
    omega
  have h11 : oddFinish n r c = false := by
    simp only [oddFinish, decide_eq_false_iff_not]
    omega
  have h12 : penultimateUp n r c = false := by
    simp only [penultimateUp, decide_eq_false_iff_not]
    omega
  have h13 : penultimateRight n r c = false := by
    simp only [penultimateRight, decide_eq_false_iff_not]
    omega
  have h14 : penultimateReturn n r c = false := by
    simp only [penultimateReturn, decide_eq_false_iff_not]
    omega
  have h15 : penultimateLeft n r c = false := by
    simp only [penultimateLeft, decide_eq_false_iff_not]
    omega
  have h16 : bottomUp n r c = false := by
    simp only [bottomUp, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem ue_pattern18 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : evenFinishFour n r c = true) :
    capture n 3 r c = some ⟨((r + 2), (c + 1)),((r + 3), (c + 2)),((r + 3), c)⟩ ∧
    landing n 3 r (c+1) r c = ((r + 3), (c + 2)) := by
  have h := hg
  simp only [evenFinishFour, inBoard, decide_eq_true_eq] at h _hon
  have h19 : evenFinishTwo n r c = false := by
    simp only [evenFinishTwo, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h19]

theorem ue_pattern19 {n r c : ℤ} (_hn : 5 ≤ n) (_hon : inBoard n r c = true)
    (hg : evenFinishTwo n r c = true) :
    capture n 3 r c = some ⟨((r + 2), (c + 1)),((r + 3), (c + 2)),((r + 2), (c + 2))⟩ ∧
    landing n 3 r (c+1) r c = ((r + 3), (c + 2)) := by
  have h := hg
  simp only [evenFinishTwo, inBoard, decide_eq_true_eq] at h _hon
  have h18 : evenFinishFour n r c = false := by
    simp only [evenFinishFour, decide_eq_false_iff_not]
    omega
  simp [capture, landing, before, hg, h18]

end OMA.Kings.Trace

namespace OMA.Kings.Trace

def ue_now (n s r c x y : ℤ) : Bool :=
  (inBoard n (x - 1) (y - 1) && downRight n (x - 1) (y - 1) && decide (1=s ∧ (x - 1)=r ∧ (y - 1)=c)) ||
  (inBoard n x (y + 1) && rightEdge n x (y + 1) && decide (1=s ∧ x=r ∧ (y + 1)=c)) ||
  (inBoard n (x - 1) (y + 1) && penultimateEdge n (x - 1) (y + 1) && decide (1=s ∧ (x - 1)=r ∧ (y + 1)=c)) ||
  (inBoard n (x + 1) y && bottomRight n (x + 1) y && decide (1=s ∧ (x + 1)=r ∧ y=c)) ||
  (inBoard n x (y + 2) && bottomLeft n x (y + 2) && decide (1=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 1) (y + 2) && bottomCorner n (x + 1) (y + 2) && decide (1=s ∧ (x + 1)=r ∧ (y + 2)=c)) ||
  (inBoard n (x - 1) y && vertical n (x - 1) y && decide (2=s ∧ (x - 1)=r ∧ y=c)) ||
  (inBoard n (x - 2) (y - 2) && bottomVertical n (x - 2) (y - 2) && decide (2=s ∧ (x - 2)=r ∧ (y - 2)=c)) ||
  (inBoard n x (y - 1) && horizontal n x (y - 1) && decide (2=s ∧ x=r ∧ (y - 1)=c)) ||
  (inBoard n x (y - 2) && horizontalEnd n x (y - 2) && decide (2=s ∧ x=r ∧ (y - 2)=c)) ||
  (inBoard n x (y + 3) && oddReturn n x (y + 3) && decide (2=s ∧ x=r ∧ (y + 3)=c)) ||
  (inBoard n x (y + 2) && oddFinish n x (y + 2) && decide (2=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 2) y && penultimateUp n (x + 2) y && decide (2=s ∧ (x + 2)=r ∧ y=c)) ||
  (inBoard n x (y - 3) && penultimateRight n x (y - 3) && decide (2=s ∧ x=r ∧ (y - 3)=c)) ||
  (inBoard n x (y + 2) && penultimateReturn n x (y + 2) && decide (2=s ∧ x=r ∧ (y + 2)=c)) ||
  (inBoard n x (y - 1) && penultimateLeft n x (y - 1) && decide (2=s ∧ x=r ∧ (y - 1)=c)) ||
  (inBoard n (x + 3) (y + 2) && bottomUp n (x + 3) (y + 2) && decide (2=s ∧ (x + 3)=r ∧ (y + 2)=c)) ||
  (inBoard n (x + 1) (y - 2) && bottomAdvance n (x + 1) (y - 2) && decide (2=s ∧ (x + 1)=r ∧ (y - 2)=c)) ||
  (inBoard n (x - 3) y && evenFinishFour n (x - 3) y && decide (3=s ∧ (x - 3)=r ∧ y=c)) ||
  (inBoard n (x - 2) (y - 2) && evenFinishTwo n (x - 2) (y - 2) && decide (3=s ∧ (x - 2)=r ∧ (y - 2)=c))

theorem ue_before (a u v s r c : ℤ) : before a u v s r (c+1) =
    (before a u v s r c || decide (a=s ∧ u=r ∧ v=c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [before,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem ue_dead (n s r c x y : ℤ) : dead n s r (c+1) x y =
    (dead n s r c x y || ue_now n s r c x y) := by
  unfold dead ue_now
  simp only [ue_before,Bool.and_or_distrib_left]
  ac_rfl

theorem ue_now_sound {n s r c x y : ℤ} (hn : 5 ≤ n) (h : ue_now n s r c x y = true) :
    ∃ e, capture n s r c = some e ∧ e.victim = (x,y) := by
  simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] at h
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19
  · rcases h0 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern0 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h1 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern1 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h2 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern2 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h3 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern3 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h4 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern4 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h5 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern5 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h6 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern6 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h7 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern7 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h8 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern8 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h9 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern9 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h10 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern10 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h11 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern11 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h12 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern12 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h13 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern13 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h14 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern14 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h15 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern15 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h16 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern16 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h17 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern17 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · rcases h18 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern18 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp
    all_goals omega
  · rcases h19 with ⟨⟨hb,hg⟩,hs,hr,hc⟩
    subst s r c
    refine ⟨_,(ue_pattern19 hn hb hg).1,?_⟩
    apply Prod.ext <;> dsimp <;> omega

theorem ue_now_complete {n s r c x y : ℤ} {e : Capture} (hb : inBoard n r c = true)
    (h : capture n s r c = some e) (hv : e.victim = (x,y)) : ue_now n s r c x y = true := by
  unfold capture at h
  by_cases hg : s = 1 ∧ downRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 1 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), (c - 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : (y + 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 2 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 3 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 4 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 5 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ vertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 1), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 1) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 6 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 2), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 2) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 7 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontal n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 8 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 9 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 3)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 3) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 10 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 11 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 2), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 2) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 12 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 3)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 3) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 13 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 14 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change (r, (c + 1)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : x = r := by omega
    have hv' : (y - 1) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 15 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 3), (c - 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 3) = r := by omega
    have hv' : (y + 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 16 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r - 1), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x + 1) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 17 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 3), c) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 3) = r := by omega
    have hv' : y = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 18 right
    left
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hg⟩ := hg
    cases h
    change ((r + 2), (c + 2)) = (x,y) at hv
    obtain ⟨hx,hy⟩ := Prod.mk.inj hv
    have hu : (x - 2) = r := by omega
    have hv' : (y - 2) = c := by omega
    simp only [ue_now,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
    iterate 19 right
    rw [hu,hv']
    exact ⟨⟨hb,hg⟩,hs.symm,rfl,rfl⟩
  rw [if_neg hg] at h
  contradiction

theorem ue_landing_act {n s r c : ℤ} {e : Capture} (hn : 5 ≤ n) (hb : inBoard n r c = true)
    (h : capture n s r c = some e) : landing n s r (c+1) r c = e.dest := by
  unfold capture at h
  by_cases hg : s = 1 ∧ downRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood0⟩ := hg
    subst s
    cases h
    exact (ue_pattern0 hn hb hgood0).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ rightEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood1⟩ := hg
    subst s
    cases h
    exact (ue_pattern1 hn hb hgood1).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ penultimateEdge n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood2⟩ := hg
    subst s
    cases h
    exact (ue_pattern2 hn hb hgood2).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood3⟩ := hg
    subst s
    cases h
    exact (ue_pattern3 hn hb hgood3).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood4⟩ := hg
    subst s
    cases h
    exact (ue_pattern4 hn hb hgood4).2
  rw [if_neg hg] at h
  by_cases hg : s = 1 ∧ bottomCorner n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood5⟩ := hg
    subst s
    cases h
    exact (ue_pattern5 hn hb hgood5).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ vertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood6⟩ := hg
    subst s
    cases h
    exact (ue_pattern6 hn hb hgood6).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomVertical n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood7⟩ := hg
    subst s
    cases h
    exact (ue_pattern7 hn hb hgood7).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontal n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood8⟩ := hg
    subst s
    cases h
    exact (ue_pattern8 hn hb hgood8).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ horizontalEnd n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood9⟩ := hg
    subst s
    cases h
    exact (ue_pattern9 hn hb hgood9).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood10⟩ := hg
    subst s
    cases h
    exact (ue_pattern10 hn hb hgood10).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ oddFinish n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood11⟩ := hg
    subst s
    cases h
    exact (ue_pattern11 hn hb hgood11).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood12⟩ := hg
    subst s
    cases h
    exact (ue_pattern12 hn hb hgood12).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateRight n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood13⟩ := hg
    subst s
    cases h
    exact (ue_pattern13 hn hb hgood13).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateReturn n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood14⟩ := hg
    subst s
    cases h
    exact (ue_pattern14 hn hb hgood14).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ penultimateLeft n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood15⟩ := hg
    subst s
    cases h
    exact (ue_pattern15 hn hb hgood15).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomUp n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood16⟩ := hg
    subst s
    cases h
    exact (ue_pattern16 hn hb hgood16).2
  rw [if_neg hg] at h
  by_cases hg : s = 2 ∧ bottomAdvance n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood17⟩ := hg
    subst s
    cases h
    exact (ue_pattern17 hn hb hgood17).2
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishFour n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood18⟩ := hg
    subst s
    cases h
    exact (ue_pattern18 hn hb hgood18).2
  rw [if_neg hg] at h
  by_cases hg : s = 3 ∧ evenFinishTwo n r c = true
  · rw [if_pos hg] at h
    obtain ⟨hs,hgood19⟩ := hg
    subst s
    cases h
    exact (ue_pattern19 hn hb hgood19).2
  rw [if_neg hg] at h
  contradiction

theorem ue_unchanged_landing {n s r c x y : ℤ} (hn : 5 ≤ n) (hb : inBoard n x y = true)
    (h : capture n s r c = none ∨ (x,y) ≠ (r,c)) :
    landing n s r (c+1) x y = landing n s r c x y := by
  have he (a : ℤ) (g : Bool) (hg : g = true → ∃ e, capture n a x y = some e) :
      (g = true ∧ before a x y s r (c+1) = true) ↔ (g = true ∧ before a x y s r c = true) := by
    rw [ue_before,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h1,h2|⟨rfl,rfl,rfl⟩⟩
      · exact ⟨h1,h2⟩
      · have ⟨e,ha⟩ := hg h1
        rcases h with h|h
        · simp [h] at ha
        · exact False.elim (h rfl)
    · rintro ⟨h1,h2⟩
      exact ⟨h1,Or.inl h2⟩
  unfold landing
  simp only [
    he 1 _ (fun h => ⟨_,(ue_pattern0 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern1 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern2 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern3 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern4 hn hb h).1⟩),
    he 1 _ (fun h => ⟨_,(ue_pattern5 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern6 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern7 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern8 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern9 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern10 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern11 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern12 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern13 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern14 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern15 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern16 hn hb h).1⟩),
    he 2 _ (fun h => ⟨_,(ue_pattern17 hn hb h).1⟩),
    he 3 _ (fun h => ⟨_,(ue_pattern18 hn hb h).1⟩),
    he 3 _ (fun h => ⟨_,(ue_pattern19 hn hb h).1⟩)]

theorem update_general {n s r c x y : ℤ} (hn : 5 ≤ n) (hb : inBoard n r c = true)
    (hx : inBoard n x y = true)
    (alive : ∀ e, capture n s r c = some e → (position n s r c r c).isSome = true) :
    position n s r (c+1) x y = match capture n s r c with
      | none => position n s r c x y
      | some e => if (x,y) = e.victim then none else if (x,y) = (r,c) then some e.dest else position n s r c x y := by
  cases hcap : capture n s r c with
  | none =>
    have h0 : ue_now n s r c x y = false := by
      cases he : ue_now n s r c x y with
      | false => rfl
      | true =>
        have ⟨_,hp,_⟩ := ue_now_sound hn he
        simp [hcap] at hp
    simp only [position,ue_dead,h0,Bool.or_false,ue_unchanged_landing hn hx (Or.inl hcap)]
  | some e =>
    by_cases hv : (x,y) = e.victim
    · have h1 := ue_now_complete hb hcap hv.symm
      simp only [position,ue_dead,h1,Bool.or_true,if_true,hv]
    · have h0 : ue_now n s r c x y = false := by
        cases he : ue_now n s r c x y with
        | false => rfl
        | true =>
          obtain ⟨v,hp,heq⟩ := ue_now_sound hn he
          rw [hcap] at hp
          cases hp
          exact False.elim (hv heq.symm)
      by_cases hi : (x,y) = (r,c)
      · obtain ⟨hr,hc⟩ := Prod.mk.inj hi
        subst r c
        have ha := alive e hcap
        simp only [position] at ha
        cases hd : dead n s x y x y with
        | true => simp [hd] at ha
        | false => simp [position,ue_dead,h0,hd,hv,ue_landing_act hn hb hcap]
      · simp only [position,ue_dead,h0,Bool.or_false,if_neg hi,if_neg hv,ue_unchanged_landing hn hx (Or.inr hi)]

end OMA.Kings.Trace
