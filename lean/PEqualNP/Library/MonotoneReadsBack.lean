import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.MonotoneNormalization
open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover

noncomputable section

local instance : DecidableEq GateOp := Classical.decEq _

private abbrev validGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private def boundGate (n : ℕ) (g : Gate) : Gate :=
  if g.inputs.all (fun i => decide (i < n)) then g else
    if g.op = .and then ⟨.or, []⟩ else ⟨.or, g.inputs.filter (fun i => decide (i < n))⟩

private def boundList : ℕ → List Gate → List Gate
  | _, [] => []
  | n, g :: gs => boundGate n g :: boundList (n+1) gs

private theorem bound_length (n : ℕ) (gs : List Gate) : (boundList n gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [boundList, ih]

private theorem bound_valid {n : ℕ} {g : Gate} (good : validGate g) : validGate (boundGate n g) := by
  unfold boundGate
  split
  · exact good
  · split
    · simp [validGate]
    · exact ⟨by simp, (List.length_filter_le ..).trans good.2⟩

private theorem bound_inputs (n : ℕ) (g : Gate) : ∀ i ∈ (boundGate n g).inputs, i < n := by
  unfold boundGate
  split
  · rename_i h
    exact fun i mem => of_decide_eq_true (List.all_eq_true.mp h i mem)
  · split
    · simp
    · intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2

private theorem filter_or (w : List Bool) (xs : List ℕ) :
    ((xs.filter (fun i => decide (i < w.length))).map (fun i => w.getD i false)).any id =
      (xs.map (fun i => w.getD i false)).any id := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i < w.length
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.any_cons, ih]
    · have zero : w.getD i false = false := List.getD_eq_default w false (by omega)
      simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.any_cons, id_eq, zero, Bool.false_or, ih]

private theorem same_gate {g : Gate} (good : validGate g) (w : List Bool) :
    (boundGate w.length g).op.eval ((boundGate w.length g).inputs.map (fun i => w.getD i false)) =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
  unfold boundGate
  split
  · rfl
  · rename_i bad
    split
    · rename_i hand
      rw [hand]
      change false = (g.inputs.map (fun i => w.getD i false)).all id
      symm
      apply Bool.eq_false_iff.mpr
      intro yes
      apply bad
      apply List.all_eq_true.mpr
      intro i hi
      apply decide_eq_true
      by_contra! outside
      have zero : w.getD i false = false := List.getD_eq_default w false outside
      have one := List.all_eq_true.mp yes _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
      change w.getD i false = true at one
      rw [zero] at one
      contradiction
    · rename_i hand
      have hop : g.op = .or := by
        have := good.1
        simpa [Set.mem_insert_iff, hand] using this
      rw [hop]
      exact filter_or w g.inputs

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem same_fold (gs : List Gate) (good : ∀ g ∈ gs, validGate g) (w : List Bool) :
    (boundList w.length gs).foldl step w = gs.foldl step w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have eq : step w (boundGate w.length g) = step w g := by
      simp only [step, same_gate (good g (by simp))]
    have len : (step w g).length = w.length+1 := by simp [step]
    simp only [boundList, List.foldl_cons, eq, ← len]
    exact ih (fun v hv => good v (by simp [hv])) _

private theorem valid_list (n : ℕ) (gs : List Gate) (good : ∀ g ∈ gs, validGate g) :
    ∀ g ∈ boundList n gs, validGate g := by
  induction gs generalizing n with
  | nil => simp [boundList]
  | cons g gs ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | tail
    · exact bound_valid (good _ (by simp))
    · exact ih (n+1) (fun x h => good x (by simp [h])) v tail

private theorem earlier_list (gs : List Gate) (n j : ℕ) (hj : j < gs.length) :
    ∀ i ∈ ((boundList n gs).getD j ⟨.or, []⟩).inputs, i < n+j := by
  induction gs generalizing n j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero => simpa [boundList] using bound_inputs n g
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      simpa [boundList, Nat.add_assoc, Nat.add_comm 1 j] using ih (n+1) j hj'

/-- Forward or missing operands evaluate to false in the desk model. Replacing
those operands gives a circuit of the same size with every read in order. -/
theorem normalize (n : ℕ) (C : Circuit) (mono : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack n D ∧ D.size = C.size ∧
      ∀ x : List Bool, x.length = n → D.eval x = C.eval x := by
  let D : Circuit := ⟨boundList n C.gates, C.output⟩
  refine ⟨D, valid_list n C.gates mono, ?_, bound_length n C.gates, ?_⟩
  · intro j hj
    exact earlier_list C.gates n j (by simpa [D, bound_length] using hj)
  · intro x len
    change ((boundList n C.gates).foldl step x).getD C.output false = (C.gates.foldl step x).getD C.output false
    rw [← len, same_fold C.gates mono x]

#print axioms normalize
end
end PEqualNP.MonotoneNormalization
