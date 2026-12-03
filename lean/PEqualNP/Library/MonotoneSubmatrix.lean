import PEqualNP.Library.MonotoneProductInputs
import PEqualNP.MetaComplexity.Helpers.RepInduced

namespace PEqualNP.TensorRectangleCertificate
open CircuitLowerBounds MetaComplexity Represents

section Submatrix
variable {a b n m : ℕ} (rows : Fin a ↪ Fin n) (cols : Fin b ↪ Fin m)

/-- Rename a selected input or gate wire. Every omitted input reads false. -/
private noncomputable def sliceWire (dead w : ℕ) : ℕ := open Classical in
  if w < n then
    if h : ∃ i, (rows i).val = w then (Classical.choose h).val else dead
  else if w < n + m then
    if h : ∃ j, n + (cols j).val = w then a + (Classical.choose h).val else dead
  else a + b + (w - (n+m))

private def renameGate (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map r⟩
private def evalStep (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun k => ws.getD k false)]

private lemma inputLength {u : Fin a} {v : Fin b} : (oneEach u v).length = a+b := by
  simp [oneEach]

private lemma inputRead (u : Fin a) (v : Fin b) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = a+v.val) := by
  rw [RepReads.oneEach_eq,RepReads.inp_getD]
  simp only [Finset.mem_insert,Finset.mem_singleton,decide_eq_decide]
  have := u.isLt
  have := v.isLt
  omega

private lemma embed_val {p q : ℕ} (f : Fin p ↪ Fin q) (x y : Fin p) :
    x.val = y.val ↔ (f x).val = (f y).val := by
  simp [Fin.val_inj]

private lemma readSlice {N : ℕ} (u : Fin a) (v : Fin b) (tail : List Bool)
    (ht : tail.length ≤ N) (w : ℕ) :
    (oneEach u v ++ tail).getD (sliceWire rows cols (a+b+N) w) false =
    (oneEach (rows u) (cols v) ++ tail).getD w false := by
  classical
  have hu := u.isLt
  have hv := v.isLt
  have hru := (rows u).isLt
  have hcv := (cols v).isLt
  by_cases raw : w < n+m
  · conv_rhs => rw [List.getD_append _ _ _ _ (by rwa [inputLength]), inputRead]
    by_cases left : w < n
    · rw [sliceWire,ite_eq_left left]
      by_cases h : ∃ i, (rows i).val = w
      · rw [dite_eq_left h,List.getD_append _ _ _ _ (by rw [inputLength]; have := (Classical.choose h).isLt; omega),inputRead]
        have e := embed_val rows (Classical.choose h) u
        have he := Classical.choose_spec h
        have hi := (Classical.choose h).isLt
        simp only [decide_eq_decide]
        omega
      · rw [dite_eq_right h,List.getD_eq_default _ _ (by rw [List.length_append,inputLength]; omega)]
        have miss : w ≠ (rows u).val := fun e => h ⟨u,e.symm⟩
        simp [miss,show w ≠ n + (cols v).val by omega]
    · rw [sliceWire,ite_eq_right left,ite_eq_left raw]
      by_cases h : ∃ j, n+(cols j).val = w
      · rw [dite_eq_left h,List.getD_append _ _ _ _ (by rw [inputLength]; have := (Classical.choose h).isLt; omega),inputRead]
        have e := embed_val cols (Classical.choose h) v
        have he := Classical.choose_spec h
        simp only [decide_eq_decide]
        omega
      · rw [dite_eq_right h,List.getD_eq_default _ _ (by rw [List.length_append,inputLength]; omega)]
        have miss : w ≠ n+(cols v).val := fun e => h ⟨v,e.symm⟩
        simp [miss,show w ≠ (rows u).val by omega]
  · simp only [sliceWire,ite_eq_right (show ¬ w < n by omega),ite_eq_right raw]
    rw [List.getD_append_right _ _ _ _ (by rw [inputLength]; omega),
      List.getD_append_right _ _ _ _ (by rw [inputLength]; omega),inputLength,inputLength]
    congr 1
    omega

-- The simulation follows the input-renaming proof in PEqualNP.MetaComplexity.Helpers.FullBorder.
private theorem simulation {N : Nat}
    (u : Fin a) (v : Fin b) (gs : List Gate) (tail : List Bool) (h : tail.length + gs.length ≤ N) :
    let r := sliceWire rows cols (a + b + N)
    ∃ out : List Bool, out.length ≤ N ∧
      (gs.map (renameGate r)).foldl evalStep (oneEach u v ++ tail) = oneEach u v ++ out ∧
      gs.foldl evalStep (oneEach (rows u) (cols v) ++ tail) =
        oneEach (rows u) (cols v) ++ out := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, by simpa using h, rfl, rfl⟩
  | cons g rest ih =>
    let old := oneEach (rows u) (cols v) ++ tail
    let bit := g.op.eval (g.inputs.map fun k => old.getD k false)
    have ht : tail.length ≤ N := by omega
    have same : (renameGate (sliceWire rows cols (a + b + N)) g).op.eval
        ((renameGate (sliceWire rows cols (a + b + N)) g).inputs.map fun k =>
          (oneEach u v ++ tail).getD k false) = bit := by
      simp only [renameGate, List.map_map, Function.comp_def, readSlice rows cols u v tail ht, bit, old]
    have bound : (tail ++ [bit]).length + rest.length ≤ N := by
      simp only [List.length_cons] at h
      simp; omega
    simpa only [List.map_cons, List.foldl_cons, evalStep, same, List.append_assoc, bit, old]
      using ih (tail ++ [bit]) bound

/-- Restricting to any injected sets of rows and columns preserves the gate budget. -/
theorem restrictSubmatrix {s : Nat}
    (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    RepSizeAtMost (fun i j => A (rows i) (cols j)) s := by
  obtain ⟨C, mono, size, rep⟩ := h
  let r := sliceWire rows cols (a + b + C.size)
  let D : Circuit := ⟨C.gates.map (renameGate r), r C.output⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using mono f hf
  · simpa [D, Circuit.size] using size
  · intro u v
    obtain ⟨out, len, hnew, hold⟩ :=
      simulation rows cols (N := C.size) u v C.gates [] (by simp [Circuit.size])
    simp only [List.append_nil] at hnew hold
    have val := rep (rows u) (cols v)
    change (C.gates.foldl evalStep _).getD C.output false = _ at val
    change ((C.gates.map (renameGate r)).foldl evalStep _).getD (r C.output) false = _
    rw [hnew, readSlice rows cols u v out len, ← hold, val]


/-- A circuit for an induced table inherits the lower bound of that table and
pays for the forced input wires that the restriction removes. -/
theorem induced_gate_bound {s L : ℕ} (A : Fin n → Fin m → Bool)
    (rowZero : ∀ i, ∃ j, A (rows i) (cols j) = false)
    (colZero : ∀ j, ∃ i, A (rows i) (cols j) = false)
    (positive : ∃ i j, A (rows i) (cols j) = true)
    (lower : ∀ t, RepSizeAtMost (fun i j => A (rows i) (cols j)) t → L ≤ t)
    (circuit : RepSizeAtMost A s) :
    L + ((forcedRows A).card + (forcedRows (fun y x => A x y)).card) ≤ s + (a+b) := by
  classical
  let R := Finset.univ.map rows
  let K := Finset.univ.map cols
  have hr (i : Fin a) : rows i ∈ R := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hc (j : Fin b) : cols j ∈ K := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨i,j,one⟩ := positive
  have hR : ∀ u ∈ R, ∃ v ∈ K, A u v = false := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj⟩ := rowZero i
    exact ⟨_,hc j,hj⟩
  have hK : ∀ v ∈ K, ∃ u ∈ R, A u v = false := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨i,hi⟩ := colZero j
    exact ⟨_,hr i,hi⟩
  obtain ⟨t,rep,saved⟩ := RepInduced.induced n m s A R K hR hK ⟨_,hr i,_,hc j,one⟩ circuit
  have small := restrictSubmatrix rows cols _ rep
  have lt : L ≤ t := lower t (by simpa [hr,hc] using small)
  have cardR : R.card = a := by simp [R]
  have cardK : K.card = b := by simp [K]
  have br := Finset.card_filter_le R (fun u => ∃ v ∈ K, A u v = true)
  have bc := Finset.card_filter_le K (fun v => ∃ u ∈ R, A u v = true)
  have er : (Finset.univ.filter (fun i => ∃ j, A i j = true ∧ ∃ k, A k j = false)).card =
      (forcedRows A).card := by unfold forcedRows; congr
  have ec : (Finset.univ.filter (fun j => ∃ i, A i j = true ∧ ∃ k, A i k = false)).card =
      (forcedRows (fun j i => A i j)).card := by unfold forcedRows; congr
  rw [er,ec] at saved
  exact le_trans (Nat.add_le_add_right lt _) (le_trans saved (Nat.add_le_add_left
    (Nat.add_le_add (br.trans_eq cardR) (bc.trans_eq cardK)) s))

end Submatrix

section Product
variable {a b n m : ℕ} {X Y : Type*}

/-- Fix the second factor at an accepted cell. The first factor's entire gate
lower bound transfers, together with the cost of the discarded forced wires. -/
theorem product_factor_gate_bound (rows : Fin n ≃ Fin a × X) (cols : Fin m ≃ Fin b × Y)
    (A : Fin a → Fin b → Bool) (B : X → Y → Bool)
    (rowZero : ∀ i, ∃ j, A i j = false) (colZero : ∀ j, ∃ i, A i j = false)
    (positive : ∃ i j, A i j = true) (x : X) (y : Y) (anchor : B x y = true)
    {L s : ℕ} (lower : ∀ t, RepSizeAtMost A t → L ≤ t)
    (circuit : RepSizeAtMost (fun i j => A (rows i).1 (cols j).1 && B (rows i).2 (cols j).2) s) :
    let P := fun i j => A (rows i).1 (cols j).1 && B (rows i).2 (cols j).2
    L + ((forcedRows P).card + (forcedRows (fun j i => P i j)).card) ≤ s + (a+b) := by
  let r : Fin a ↪ Fin n := ⟨fun i => rows.symm (i,x),fun i j h => congrArg Prod.fst (rows.symm.injective h)⟩
  let c : Fin b ↪ Fin m := ⟨fun j => cols.symm (j,y),fun i j h => congrArg Prod.fst (cols.symm.injective h)⟩
  have hr (i : Fin a) : rows (r i) = (i,x) := rows.apply_symm_apply _
  have hc (j : Fin b) : cols (c j) = (j,y) := cols.apply_symm_apply _
  apply induced_gate_bound r c _ _ _ _ _ circuit
  · simpa only [hr,hc,anchor,Bool.and_true] using rowZero
  · simpa only [hr,hc,anchor,Bool.and_true] using colZero
  · simpa only [hr,hc,anchor,Bool.and_true] using positive
  · simpa only [hr,hc,anchor,Bool.and_true] using lower

private lemma all_product_rows {a b n m : ℕ} {X Y : Type*}
    (rows : Fin n ≃ Fin a × X) (cols : Fin m ≃ Fin b × Y)
    (A : Fin a → Fin b → Bool) (B : X → Y → Bool)
    (aPos : ∀ i, ∃ j, A i j = true) (aZero : ∀ j, ∃ i, A i j = false)
    (bPos : ∀ x, ∃ y, B x y = true) :
    forcedRows (fun i j => A (rows i).1 (cols j).1 && B (rows i).2 (cols j).2) = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro u
  obtain ⟨j,hj⟩ := aPos (rows u).1
  obtain ⟨i,hi⟩ := aZero j
  obtain ⟨y,hy⟩ := bPos (rows u).2
  simp only [forcedRows,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨cols.symm (j,y),?_,rows.symm (i,(rows u).2),?_⟩
  · simp [hj,hy]
  · simp [hi]

/-- For a factor with a zero and a one on every row and column, its gate count
above its number of input wires transfers to every product with an active table. -/
theorem product_factor_excess (rows : Fin n ≃ Fin a × X) (cols : Fin m ≃ Fin b × Y)
    (A : Fin a → Fin b → Bool) (B : X → Y → Bool)
    (rowPos : ∀ i, ∃ j, A i j = true) (rowZero : ∀ i, ∃ j, A i j = false)
    (colPos : ∀ j, ∃ i, A i j = true) (colZero : ∀ j, ∃ i, A i j = false)
    (rowActive : ∀ x, ∃ y, B x y = true) (colActive : ∀ y, ∃ x, B x y = true)
    (positive : ∃ i j, A i j = true) (anchor : ∃ x y, B x y = true)
    {L s : ℕ} (lower : ∀ t, RepSizeAtMost A t → L ≤ t)
    (circuit : RepSizeAtMost (fun i j => A (rows i).1 (cols j).1 && B (rows i).2 (cols j).2) s) :
    L + (n+m) ≤ s + (a+b) := by
  obtain ⟨x,y,h⟩ := anchor
  have saved := product_factor_gate_bound rows cols A B rowZero colZero positive x y h lower circuit
  have left := all_product_rows rows cols A B rowPos colZero rowActive
  have right := all_product_rows cols rows (fun j i => A i j) (fun y x => B x y) colPos rowZero colActive
  simpa only [left,right,Finset.card_univ,Fintype.card_fin] using saved

end Product


end PEqualNP.TensorRectangleCertificate
