import SignedValues

namespace PEqualNP.Outside.V_meta_124687__k15.Signed
open PEqualNP.ReadOncePairs

structure Rectangles (val : ℕ → ℕ → Bool) (s : Finset ℕ) (z : ℕ → Bool) where
  row : ℕ → ℕ → Prop
  col : ℕ → ℕ → Prop
  row_ok : ∀ {i w}, row i w → w ∈ s ∧ val w i = true
  col_ok : ∀ {j w}, col j w → w ∈ s ∧ val w j = false
  cell : ∀ {i j}, z i = true → z j = false → ∃! w, row i w ∧ col j w

def Rectangles.leaf (val : ℕ → ℕ → Bool) (w : ℕ) : Rectangles val {w} (val w) where
  row i v := v = w ∧ val w i = true
  col j v := v = w ∧ val w j = false
  row_ok := by rintro i v ⟨rfl, hi⟩; exact ⟨by simp, hi⟩
  col_ok := by rintro j v ⟨rfl, hj⟩; exact ⟨by simp, hj⟩
  cell := by intro i j hi hj; exact ⟨w, ⟨⟨rfl, hi⟩, ⟨rfl, hj⟩⟩, fun v hv => hv.1.1⟩

private theorem unique_left {val : ℕ → ℕ → Bool} {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ → Bool} (a : Rectangles val l x) (b : Rectangles val r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, (a.row i w ∨ b.row i w) ∧ a.col j w := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨Or.inl hp, hn⟩, ?_⟩
  rintro v ⟨ha | hb, hc⟩
  · exact hu v ⟨ha, hc⟩
  · exact False.elim (hd (a.col_ok hc).1 (b.row_ok hb).1)

private theorem unique_col_left {val : ℕ → ℕ → Bool} {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ → Bool} (a : Rectangles val l x) (b : Rectangles val r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, a.row i w ∧ (a.col j w ∨ b.col j w) := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨hp, Or.inl hn⟩, ?_⟩
  rintro v ⟨hr, ha | hb⟩
  · exact hu v ⟨hr, ha⟩
  · exact False.elim (hd (a.row_ok hr).1 (b.col_ok hb).1)

def Rectangles.meet {val : ℕ → ℕ → Bool} {l r : Finset ℕ} {x y : ℕ → Bool} (hd : Disjoint l r) (a : Rectangles val l x) (b : Rectangles val r y) :
    Rectangles val (l ∪ r) (fun i => x i && y i) where
  row i w := a.row i w ∨ b.row i w
  col j w := if x j then b.col j w else a.col j w
  row_ok := by
    rintro i w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    intro j w hw
    split at hw
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Bool.and_eq_true] at hi
    cases hx : x j with
    | false => simpa only [hx, Bool.false_eq_true, ite_false] using unique_left hd a b i j (a.cell hi.1 hx)
    | true =>
      have hy : y j = false := by simpa [hx] using hj
      simpa only [hx, ite_true, or_comm (a := b.row i _)] using unique_left hd.symm b a i j (b.cell hi.2 hy)

def Rectangles.join {val : ℕ → ℕ → Bool} {l r : Finset ℕ} {x y : ℕ → Bool} (hd : Disjoint l r) (a : Rectangles val l x) (b : Rectangles val r y) :
    Rectangles val (l ∪ r) (fun i => x i || y i) where
  row i w := if x i then a.row i w else b.row i w
  col j w := a.col j w ∨ b.col j w
  row_ok := by
    intro i w hw
    split at hw
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    rintro j w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Bool.or_eq_false_iff] at hj
    cases hx : x i with
    | true => simpa only [hx, ite_true] using unique_col_left hd a b i j (a.cell hx hj.1)
    | false =>
      have hy : y i = true := by simpa [hx] using hi
      simpa only [hx, Bool.false_eq_true, ite_false, or_comm (a := b.col j _)] using
        unique_col_left hd.symm b a i j (b.cell hy hj.2)


private theorem rectangles_of_formula {s : Finset ℕ} (f : Formula ℕ s) (val : ℕ → ℕ → Bool) :
    Nonempty (Rectangles val s (fun i => evaluate f (fun w => val w i))) := by
  induction f with
  | var w => exact ⟨Rectangles.leaf val w⟩
  | meet l r disjoint left right =>
    obtain ⟨a⟩ := left
    obtain ⟨b⟩ := right
    exact ⟨Rectangles.meet disjoint a b⟩
  | join l r disjoint left right =>
    obtain ⟨a⟩ := left
    obtain ⟨b⟩ := right
    exact ⟨Rectangles.join disjoint a b⟩

/-- A per-input sign and one disjoint Karchmer–Wigderson rectangle per live
wire. Coverage and uniqueness are both required on every promised pair. -/
structure SignedRectangles (m z : ℕ) (s : Finset ℕ) where
  sign : ℕ → Bool
  row : ℕ → ℕ → Prop
  col : ℕ → ℕ → Prop
  row_ok : ∀ {i w}, row i w → w ∈ s ∧ (w.testBit i != sign w) = true
  col_ok : ∀ {j w}, col j w → w ∈ s ∧ (w.testBit j != sign w) = false
  cell : ∀ {i j}, m.testBit i = true → m.testBit j = true →
    z.testBit i = true → z.testBit j = false → ∃! w, row i w ∧ col j w

theorem signed_rectangles_required {m z nu k : ℕ} {s : Finset ℕ} {zs : List ℕ}
    (trace : liveTrace (bopM m) (uopM m) z nu zs s) (length : zs.length ≤ k) (tight : s.card = k)
    (requires : ¬ build (bopM m) (uopM m) z k 0 s) : Nonempty (SignedRectangles m z s) := by
  obtain ⟨sign, f, observed⟩ := read_once_signed_at_one_extra_gate trace length tight requires
  obtain ⟨tiles⟩ := rectangles_of_formula f (fun w i => w.testBit i != sign w)
  refine ⟨⟨sign, tiles.row, tiles.col, tiles.row_ok, tiles.col_ok, ?_⟩⟩
  intro i j mi mj hi hj
  exact tiles.cell ((observed i mi).trans hi) ((observed j mj).trans hj)

end PEqualNP.Outside.V_meta_124687__k15.Signed

#print axioms PEqualNP.Outside.V_meta_124687__k15.Signed.signed_rectangles_required
