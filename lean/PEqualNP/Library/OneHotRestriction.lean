import Mathlib.Tactic
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/-! # Restricting one-hot circuits to selected rows and columns -/

namespace PEqualNP.OneHotRestriction

open CircuitLowerBounds MetaComplexity

private def allowed (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def readGate (g : Gate) (value : ℕ → Bool) : Bool :=
  g.op.eval (g.inputs.map value)

private def restrictGate (r : ℕ → Option ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.any (fun i => (r i).isNone) then ⟨.or, []⟩
            else ⟨.and, g.inputs.filterMap r⟩
  | .not => ⟨.not, (g.inputs.take 1).filterMap r⟩
  | op => ⟨op, g.inputs.filterMap r⟩

private lemma gate_correct (r : ℕ → Option ℕ) (g : Gate) (h : allowed g) (v : ℕ → Bool) :
    readGate (restrictGate r g) v = readGate g (fun i => (r i).elim false v) := by
  obtain ⟨op,ins⟩ := g
  change (op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ ins.length ≤ 2) at h
  obtain ⟨basis, size⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at basis
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · rcases basis with rfl | rfl | rfl <;> rfl
  · rcases basis with rfl | rfl | rfl <;> cases h₁ : r a <;>
      simp [readGate, restrictGate, GateOp.eval, h₁]
  · rcases basis with rfl | rfl | rfl <;> cases h₁ : r a <;> cases h₂ : r b <;>
      simp [readGate, restrictGate, GateOp.eval, h₁, h₂]
  · simp at size

private lemma gate_allowed (r : ℕ → Option ℕ) (g : Gate) (h : allowed g) :
    allowed (restrictGate r g) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨basis,sz⟩ := h
  change op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) at basis
  change ins.length ≤ 2 at sz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at basis
  rcases basis with rfl | rfl | rfl
  · simp only [restrictGate]
    split <;> simp [allowed, (List.length_filterMap_le r ins).trans sz]
  · simp [restrictGate, allowed, (List.length_filterMap_le r ins).trans sz]
  · have bound := (List.length_filterMap_le r (ins.take 1)).trans ((List.length_take_le 1 ins).trans (by decide : 1 ≤ 2))
    simp [restrictGate, allowed, bound]

private lemma gate_inputs (r : ℕ → Option ℕ) (g : Gate) {j : ℕ}
    (h : j ∈ (restrictGate r g).inputs) : ∃ i ∈ g.inputs, r i = some j := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp only [restrictGate] at h
  case and => split at h <;> simp_all [List.mem_filterMap]
  case not =>
    obtain ⟨i,mem,hi⟩ := List.mem_filterMap.mp h
    exact ⟨i,(List.take_sublist (l := ins) 1).subset mem,hi⟩
  all_goals exact List.mem_filterMap.mp h

private lemma gate_not (r : ℕ → Option ℕ) (g : Gate) :
    (restrictGate r g).op = .not ↔ g.op = .not := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp [restrictGate]
  split <;> simp

private def wire {N n : ℕ} (ρ : Fin N → Option (Fin n)) (i : ℕ) : Option ℕ :=
  if hi : i < N then (ρ ⟨i,hi⟩).map Fin.val else some (n + (i - N))

private lemma wire_lt {N n k i j : ℕ} (ρ : Fin N → Option (Fin n))
    (hi : i < N + k) (hj : wire ρ i = some j) : j < n + k := by
  unfold wire at hj
  split at hj
  next h =>
    cases hρ : ρ ⟨i,h⟩ with
    | none => simp [hρ] at hj
    | some a => simp [hρ] at hj; omega
  next => simp only [Option.some.injEq] at hj; omega

private def oldInput {N n} (ρ : Fin N → Option (Fin n)) (x : Fin n → Bool) :=
  List.ofFn (fun i => (ρ i).elim false x)

private lemma histories {N n} (ρ : Fin N → Option (Fin n)) (x : Fin n → Bool)
    (hist : List Bool) (i : ℕ) :
    ((wire ρ i).elim false (fun j => (List.ofFn x ++ hist).getD j false)) =
      (oldInput ρ x ++ hist).getD i false := by
  by_cases h : i < N
  · rw [List.getD_append _ _ _ _ (by simpa [oldInput] using h)]
    unfold oldInput
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h]
    cases e : ρ ⟨i,h⟩ with
    | none => simp [wire, h, e]
    | some j =>
      simp only [wire, dite_eq_left h, e, Option.map_some, Option.elim_some, Option.getD_some]
      rw [List.getD_append _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD, j.isLt]
  · simp only [wire, dite_eq_right h, Option.elim_some, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simpa [oldInput] using Nat.le_of_not_gt h)]
    simp [oldInput]

private def step (w : List Bool) (g : Gate) := w ++ [readGate g (fun i => w.getD i false)]

private lemma run_gates {N n} (ρ : Fin N → Option (Fin n)) (x : Fin n → Bool)
    (gs : List Gate) (good : ∀ g ∈ gs, allowed g) (hist : List Bool) :
    ∃ tail : List Bool, tail.length = hist.length + gs.length ∧
      gs.foldl step (oldInput ρ x ++ hist) = oldInput ρ x ++ tail ∧
      (gs.map (restrictGate (wire ρ))).foldl step (List.ofFn x ++ hist) = List.ofFn x ++ tail := by
  induction gs generalizing hist with
  | nil => exact ⟨hist, by simp, rfl, rfl⟩
  | cons g gs ih =>
    let val := readGate g (fun i => (oldInput ρ x ++ hist).getD i false)
    have hval : readGate (restrictGate (wire ρ) g) (fun j => (List.ofFn x ++ hist).getD j false) = val := by
      rw [gate_correct _ _ (good _ (by simp))]
      exact congrArg (readGate g) (funext (histories ρ x hist))
    obtain ⟨tail, length, a, b⟩ := ih (fun q h => good q (List.mem_cons_of_mem _ h)) (hist ++ [val])
    refine ⟨tail, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using length, ?_, ?_⟩
    · simpa only [List.foldl_cons, step, List.append_assoc, val] using a
    · simpa only [List.map_cons, List.foldl_cons, step, hval, List.append_assoc] using b

private def restricted {N n} (ρ : Fin N → Option (Fin n)) (C : Circuit) : Circuit :=
  ⟨C.gates.map (restrictGate (wire ρ)), (wire ρ C.output).getD (n + C.gates.length)⟩

/-- Fix any original input to false or identify it with an input of a smaller instance.
Each old gate has one new gate and every NOT is retained, including a NOT with no operands. -/
theorem circuit_restriction {N n : ℕ} (ρ : Fin N → Option (Fin n)) (C : Circuit)
    (fan : FanInTwo C) (back : NestedCover.ReadsBack N C) :
    ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack n D ∧ D.size = C.size ∧
      NotBracket.notCount D = NotBracket.notCount C ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        C.eval (List.ofFn (fun i => (ρ i).elim false x)) := by
  refine ⟨restricted ρ C, ?_, ?_, by simp [Circuit.size, restricted], ?_, ?_⟩
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    exact gate_allowed _ _ (fan q hq)
  · intro j hj i hi
    change j < (C.gates.map _).length at hj
    rw [List.length_map] at hj
    have get : NestedCover.gateAt (restricted ρ C) j = restrictGate (wire ρ) (NestedCover.gateAt C j) := by
      simp [NestedCover.gateAt, restricted, hj]
    rw [get] at hi
    obtain ⟨q, hq, qr⟩ := gate_inputs _ _ hi
    exact wire_lt _ (back j hj q hq) qr
  · unfold NotBracket.notCount
    change ((C.gates.map _).filter _).length = (C.gates.filter _).length
    generalize C.gates = gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases v : g.op = .not
      · simp [v, (gate_not (wire ρ) g).mpr v, ih]
      · simp [v, (gate_not (wire ρ) g).not.mpr v, ih]
  · intro x
    obtain ⟨tail, length, a, b⟩ := run_gates ρ x C.gates fan []
    simp only [List.append_nil, List.length_nil, Nat.zero_add] at a b length
    change ((C.gates.map _).foldl step (List.ofFn x)).getD _ false =
      (C.gates.foldl step (oldInput ρ x)).getD C.output false
    rw [a,b, ← histories ρ x tail C.output]
    cases k : wire ρ C.output with
    | none => simp [restricted, k, length]
    | some i => simp [restricted, k]

private def pairInput {n m} (u : Fin n) (v : Fin m) : Fin (n + m) → Bool :=
  Fin.addCases (fun i => decide (i = u)) (fun j => decide (j = v))

private lemma pairInput_eq {n m} (u : Fin n) (v : Fin m) :
    List.ofFn (pairInput u v) = Represents.oneEach u v := by
  rw [List.ofFn_add]
  simp [pairInput, Represents.oneEach]
  funext i
  change pairInput u v (Fin.castAdd m i) = decide (i = u)
  simp [pairInput]

private lemma marked_preimage {a A} (e : Fin a ↪ Fin A) (x : Fin a) (i : Fin A) :
    (Function.partialInv e i).elim false (fun y => decide (y = x)) = decide (i = e x) := by
  by_cases h : i = e x
  · subst i
    simp [Function.partialInv_left e.injective]
  · cases hd : Function.partialInv e i with
    | none => simp [h]
    | some y =>
      have hy : e y = i := (e.injective.isPartialInv y i).mp hd
      have ne : y ≠ x := by rintro rfl; exact h hy.symm
      simp [ne,h]

/-- A circuit for a table restricts to any embedded submatrix. Both the number of
gates and the number of NOT gates can be kept exactly, with earlier-wire reads. -/
theorem submatrix_circuit {n m N M : ℕ} (rows : Fin n ↪ Fin N) (cols : Fin m ↪ Fin M)
    {A : Fin N → Fin M → Bool} {C : Circuit} (fan : FanInTwo C)
    (back : NestedCover.ReadsBack (N + M) C) (correct : Represents.Represents A C) :
    ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack (n + m) D ∧ D.size = C.size ∧
      NotBracket.notCount D = NotBracket.notCount C ∧
      Represents.Represents (fun i j => A (rows i) (cols j)) D := by
  let ρ : Fin (N + M) → Option (Fin (n + m)) := Fin.addCases
    (fun i => (Function.partialInv rows i).map (Fin.castAdd m))
    (fun j => (Function.partialInv cols j).map (Fin.natAdd n))
  obtain ⟨D, fanD, backD, sizeD, notD, evalD⟩ := circuit_restriction ρ C fan back
  refine ⟨D, fanD, backD, sizeD, notD, ?_⟩
  intro u v
  change D.eval (Represents.oneEach u v) = A (rows u) (cols v)
  rw [← pairInput_eq, evalD, ← correct (rows u) (cols v), ← pairInput_eq]
  apply congrArg C.eval
  apply congrArg List.ofFn
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    have h := marked_preimage rows u i
    cases e : Function.partialInv rows i <;> simpa [ρ, pairInput, e] using h
  · intro i
    have h := marked_preimage cols v i
    cases e : Function.partialInv cols i <;> simpa [ρ, pairInput, e] using h

/-- Fix one accepted cell of the second factor. Any gate lower bound for the
first table at a given NOT budget holds for their product at that same budget.
Rows and columns of the product each use one active wire for the whole pair. -/
theorem tensor_gate_lower {n m p q k b : ℕ}
    (A : Fin n → Fin m → Bool) (B : Fin p → Fin q → Bool)
    (u : Fin p) (v : Fin q) (accepted : B u v = true)
    (lower : ∀ D : Circuit, FanInTwo D → NestedCover.ReadsBack (n + m) D →
      NotBracket.notCount D ≤ b → Represents.Represents A D → k ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (back : NestedCover.ReadsBack (n * p + m * q) C)
    (budget : NotBracket.notCount C ≤ b)
    (correct : Represents.Represents (fun i j =>
      let r : Fin n × Fin p := finProdFinEquiv.symm i
      let c : Fin m × Fin q := finProdFinEquiv.symm j
      A r.1 c.1 && B r.2 c.2) C) : k ≤ C.size := by
  let rows : Fin n ↪ Fin (n * p) :=
    ⟨fun i => finProdFinEquiv (i,u), fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  let cols : Fin m ↪ Fin (m * q) :=
    ⟨fun j => finProdFinEquiv (j,v), fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  obtain ⟨D,fanD,backD,sizeD,notD,correctD⟩ := submatrix_circuit rows cols fan back correct
  rw [← sizeD]
  apply lower D fanD backD (notD.trans_le budget)
  intro i j
  have h := correctD i j
  change D.eval _ = (A ((finProdFinEquiv.symm (finProdFinEquiv (i,u))).1)
       ((finProdFinEquiv.symm (finProdFinEquiv (j,v))).1) &&
    B ((finProdFinEquiv.symm (finProdFinEquiv (i,u))).2)
       ((finProdFinEquiv.symm (finProdFinEquiv (j,v))).2)) at h
  simpa only [Equiv.symm_apply_apply, accepted, Bool.and_true] using h

end PEqualNP.OneHotRestriction
