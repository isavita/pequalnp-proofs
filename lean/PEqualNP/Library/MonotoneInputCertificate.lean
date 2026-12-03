import PEqualNP.Library.MonotoneRectangleBound

/-!
# Input certificates with a gate count

Fix one input and its output value. At an AND gate that is false there, one
false parent suffices to certify the gate. At an OR gate that is false there,
retain both parents. For a true output, interchange AND and OR. During backward
traversal, count a multiply used gate only once. At most one more input than
the number of branching gates suffices to certify the output on every sample.
-/

namespace PEqualNP.MonotoneInputCertificate
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound Finset

variable {X : Type*}

private def val (w : X → List Bool) (i : Nat) (x : X) : Bool := (w x).getD i false

private def eval (w : X → List Bool) (g : Gate) (x : X) : Bool :=
  g.op.eval (g.inputs.map fun i => val w i x)

private def appendGate (w : X → List Bool) (g : Gate) (x : X) : List Bool := w x ++ [eval w g x]

private def run : List Gate → (X → List Bool) → X → List Bool
  | [], w => w
  | g :: gs, w => run gs (appendGate w g)

private theorem run_eval (gates : List Gate) (w : X → List Bool) (x : X) :
    run gates w x = gates.foldl (fun ws g =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]) (w x) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih (appendGate w g)

private theorem last_value {n : Nat} {w : X → List Bool} (len : ∀ x, (w x).length = n)
    (g : Gate) (x : X) : val (appendGate w g) n x = eval w g x := by
  simp [val,appendGate,←len x]

private theorem other_value {n : Nat} {w : X → List Bool} (len : ∀ x, (w x).length = n)
    (g : Gate) {i : Nat} (other : i ≠ n) (x : X) : val (appendGate w g) i x = val w i x := by
  by_cases small : i < (w x).length
  · simp only [val,appendGate,List.getD_eq_getElem,small]
    have hin : i < (w x ++ [eval w g x]).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hin,List.getElem_append_left small]
  · have a : (w x).length ≤ i := Nat.le_of_not_gt small
    have b : (w x ++ [eval w g x]).length ≤ i := by simp; have := len x; omega
    simp only [val,appendGate,List.getD_eq_default _ _ a,List.getD_eq_default _ _ b]

private def IsCertificate (pool : X → List Bool) (anchor : X) (pol : Bool) (S : Finset Nat)
    (target : X → Prop) : Prop :=
  (∀ i ∈ S, val pool i anchor = pol) ∧
  ∀ x, target x → ∃ i ∈ S, val pool i x ≠ pol

private def fromGate (w : X → List Bool) (g : Gate) (anchor : X) (pol : Bool) (S : Finset Nat) : Prop :=
  IsCertificate w anchor pol S (fun x => eval w g x ≠ pol)

private theorem local_certificate (w : X → List Bool) (g : Gate) (anchor : X) (pol : Bool)
    (valid : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (fixed : eval w g anchor = pol) :
    ∃ S : Finset Nat, S.card ≤ 1 + (if branches (!pol) g then 1 else 0) ∧ fromGate w g anchor pol S := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨opOk,arity⟩ := valid
  change op ∈ ({GateOp.and,GateOp.or} : Set GateOp) at opOk
  change ins.length ≤ 2 at arity
  have kinds : op = .and ∨ op = .or := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using opOk
  subst pol
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, ins⟩⟩⟩
  · rcases kinds with rfl | rfl <;> exact ⟨∅,by simp,by simp [fromGate,IsCertificate,eval,GateOp.eval]⟩
  · rcases kinds with rfl | rfl <;> exact ⟨{a},by simp,by simp [fromGate,IsCertificate,eval,GateOp.eval]⟩
  · let parents : Finset Nat := match op with
      | .and => if !val w a anchor then {a} else if !val w b anchor then {b} else {a,b}
      | _ => if val w a anchor then {a} else if val w b anchor then {b} else {a,b}
    refine ⟨parents,?_,?_,?_⟩
    · rcases kinds with rfl | rfl <;> cases hA : val w a anchor <;> cases hB : val w b anchor <;>
        simp [parents,hA,hB,branches,eval,GateOp.eval] <;> exact card_le_two
    · rcases kinds with rfl | rfl <;> cases hA : val w a anchor <;> cases hB : val w b anchor <;>
        simp_all [parents,eval,GateOp.eval]
    · intro x hx
      rcases kinds with rfl | rfl <;> cases hA : val w a anchor <;> cases hB : val w b anchor <;>
        cases va : val w a x <;> cases vb : val w b x <;> simp_all [parents,eval,GateOp.eval]
  · simp at arity

private theorem trace_certificate (gs : List Gate) (w : X → List Bool) (n : Nat)
    (len : ∀ x, (w x).length = n) (hm : Monotone2 ⟨gs,0⟩) (anchor : X) (pol : Bool)
    (demand : Finset Nat) (atBase : ∀ i ∈ demand, val (run gs w) i anchor = pol) :
    ∃ S : Finset Nat, S.card ≤ demand.card + gs.countP (branches (!pol)) ∧
      IsCertificate w anchor pol S (fun x => ∃ i ∈ demand, val (run gs w) i x ≠ pol) := by
  induction gs generalizing w n with
  | nil => exact ⟨demand,by simp,atBase,fun _ h => h⟩
  | cons g gs ih =>
    have tail : Monotone2 ⟨gs,0⟩ := fun t ht => hm t (List.mem_cons_of_mem _ ht)
    obtain ⟨chosen,cost,base,cover⟩ := ih (appendGate w g) (n+1)
      (fun x => by simp [appendGate,len x]) tail atBase
    by_cases live : n ∈ chosen
    · have fixed : eval w g anchor = pol := (last_value len g anchor).symm.trans (base n live)
      obtain ⟨parents,price,src,replace⟩ := local_certificate w g anchor pol (hm g List.mem_cons_self) fixed
      let before := chosen.erase n
      have other {i} (h : i ∈ before) : i ≠ n ∧ i ∈ chosen := mem_erase.mp h
      refine ⟨before ∪ parents,?_,?_,?_⟩
      · have first : before.card + 1 = chosen.card := card_erase_add_one live
        have bound := card_union_le before parents
        simp only [List.countP_cons]
        cases flag : branches (!pol) g <;> simp [flag] at price ⊢ <;> omega
      · intro i hi
        rcases mem_union.mp hi with old | extra
        · exact (other_value len g (other old).1 anchor).symm.trans (base i (other old).2)
        · exact src _ extra
      · intro x changeAt
        obtain ⟨i,member,test⟩ := cover x changeAt
        by_cases eq : i = n
        · subst i
          rw [last_value len g x] at test
          obtain ⟨k,hk,diff⟩ := replace x test
          exact ⟨k,mem_union_right _ hk,diff⟩
        · exact ⟨i,mem_union_left _ (mem_erase.mpr ⟨eq,member⟩),other_value len g eq x ▸ test⟩
    · refine ⟨chosen,?_,?_,?_⟩
      · simp only [List.countP_cons]; split <;> omega
      · intro i hi
        have ne : i ≠ n := fun e => live (e ▸ hi)
        exact (other_value len g ne anchor).symm.trans (base i hi)
      · intro x hx
        obtain ⟨i,hi,diff⟩ := cover x hx
        exact ⟨i,hi,other_value len g (fun e => live (e ▸ hi)) x ▸ diff⟩

/-- Fix a sample where the output is `pol`. A set of input coordinates of
size at most one plus the OR count (for false) or AND count (for true) certifies
the output. Every sample with a different output changes a coordinate in the
set. Circuits may reuse wires and may point to an input as their output. -/
theorem input_certificate (C : Circuit) (hm : Monotone2 C) (inputs : X → List Bool)
    (n : Nat) (len : ∀ x, (inputs x).length = n) (anchor : X) (pol : Bool)
    (fixed : C.eval (inputs anchor) = pol) :
    ∃ S : Finset Nat, S.card ≤ gateCount (!pol) C + 1 ∧
      (∀ i ∈ S, (inputs anchor).getD i false = pol) ∧
      ∀ x, C.eval (inputs x) ≠ pol → ∃ i ∈ S, (inputs x).getD i false ≠ pol := by
  have correct (x : X) : val (run C.gates inputs) C.output x = C.eval (inputs x) := by
    unfold val
    rw [run_eval]
    rfl
  obtain ⟨S,cost,h,changeAt⟩ := trace_certificate C.gates inputs n len (fun g hg => hm g hg) anchor pol {C.output}
    (by intro i hi; obtain rfl := mem_singleton.mp hi; exact (correct anchor).trans fixed)
  refine ⟨S,by simpa [gateCount,Nat.add_comm] using cost,h,?_⟩
  intro x hx
  exact changeAt x ⟨C.output,mem_singleton_self _, (correct x) ▸ hx⟩

/-- When opposite-valued samples cannot share a changed coordinate that is
eligible at the anchor, selecting one coordinate per sample is injective. -/
theorem disjoint_samples {J : Type*} [Fintype J] (C : Circuit) (hm : Monotone2 C)
    (inputs : X → List Bool) (n : Nat) (len : ∀ x, (inputs x).length = n)
    (anchor : X) (pol : Bool) (fixed : C.eval (inputs anchor) = pol) (sample : J → X)
    (opposite : ∀ i, C.eval (inputs (sample i)) ≠ pol)
    (disjoint : ∀ k, (inputs anchor).getD k false = pol → ∀ i j,
      (inputs (sample i)).getD k false ≠ pol → (inputs (sample j)).getD k false ≠ pol → i = j) :
    Fintype.card J ≤ gateCount (!pol) C + 1 := by
  classical
  obtain ⟨S,budget,eligible,cover⟩ := input_certificate C hm inputs n len anchor pol fixed
  have hit (i : J) : ∃ k : ↥S, (inputs (sample i)).getD k.val false ≠ pol := by
    obtain ⟨k,mem,diff⟩ := cover (sample i) (opposite i)
    exact ⟨⟨k,mem⟩,diff⟩
  choose mark changed using hit
  have inj : Function.Injective mark := by
    intro i j eq
    exact disjoint _ (eligible _ (mark i).property) i j (changed i) (eq ▸ changed j)
  exact (Fintype.card_coe S ▸ Fintype.card_le_of_injective mark inj).trans budget

private theorem indicator_on {n : Nat} (x : Fin n) (k : Nat) :
    (List.ofFn (fun i : Fin n => decide (i = x))).getD k false = true ↔ k = x.val := by
  by_cases h : k < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [List.getElem_ofFn,Fin.ext_iff]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
    omega

/-- The active input indices for a cell are its row index and its column
index offset by the number of rows. -/
theorem oneEach_on {n m : Nat} (x : Fin n) (y : Fin m) (k : Nat) :
    (Represents.oneEach x y).getD k false = true ↔ k = x.val ∨ k = n + y.val := by
  unfold Represents.oneEach
  by_cases h : k < n
  · rw [List.getD_append _ _ _ _ (by simpa using h),indicator_on]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),indicator_on,List.length_ofFn]
    omega

/-- A matching in the accepted cells of a table with a rejected cell forces
at least the matching size minus one OR gates. -/
theorem matching_or_bound {J : Type*} [Fintype J] {n m : Nat} {A : Fin n → Fin m → Bool}
    (r : J → Fin n) (c : J → Fin m) (rows : Function.Injective r) (cols : Function.Injective c)
    (yes : ∀ i, A (r i) (c i) = true) (no : ∃ x y, A x y = false)
    (C : Circuit) (hm : Monotone2 C) (rep : Represents.Represents A C) :
    Fintype.card J ≤ gateCount true C + 1 := by
  obtain ⟨x,y,rejected⟩ := no
  let inp (p : Fin n × Fin m) := Represents.oneEach p.1 p.2
  apply disjoint_samples C hm inp (n+m) (fun p => by simp [inp,Represents.oneEach]) (x,y) false
    ((rep x y).trans rejected) (fun i => (r i,c i)) (fun i => Bool.not_eq_false _ |>.mpr ((rep _ _).trans (yes i)))
  intro k _ i j hi hj
  have left := (oneEach_on (r i) (c i) k).mp (Bool.not_eq_false _ |>.mp hi)
  have right := (oneEach_on (r j) (c j) k).mp (Bool.not_eq_false _ |>.mp hj)
  rcases left with hr | hc <;> rcases right with hr' | hc'
  · exact rows (Fin.ext (hr.symm.trans hr'))
  · have := (r i).isLt; omega
  · have := (r j).isLt; omega
  · exact cols (Fin.ext (by omega))

/-- Accepted matchings multiply across independent factors. A rejected tuple
then turns their product into a lower bound on the number of OR gates. -/
theorem tensor_matching_or_bound {I : Type*} [Fintype I] [DecidableEq I] {X Y J : I → Type*}
    [∀ i, Fintype (J i)] (A : ∀ i, X i → Y i → Bool) (r : ∀ i, J i → X i) (c : ∀ i, J i → Y i)
    (rows : ∀ i, Function.Injective (r i)) (cols : ∀ i, Function.Injective (c i))
    (yes : ∀ i j, A i (r i j) (c i j) = true) (x : ∀ i, X i) (y : ∀ i, Y i)
    (bad : ∃ i, A i (x i) (y i) = false) {n m : Nat}
    (rowEnum : Fin n ≃ (∀ i, X i)) (colEnum : Fin m ≃ (∀ i, Y i)) (C : Circuit) (hm : Monotone2 C)
    (rep : Represents.Represents (fun u v => TensorRectangleCertificate.tableProduct A (rowEnum u) (colEnum v)) C) :
    (∏ i, Fintype.card (J i)) ≤ gateCount true C + 1 := by
  classical
  let row (t : ∀ i, J i) := rowEnum.symm (fun i => r i (t i))
  let col (t : ∀ i, J i) := colEnum.symm (fun i => c i (t i))
  have ri : Function.Injective row := fun _ _ eq => funext fun i => rows i (congrFun (rowEnum.symm.injective eq) i)
  have ci : Function.Injective col := fun _ _ eq => funext fun i => cols i (congrFun (colEnum.symm.injective eq) i)
  have all (t : ∀ i, J i) : TensorRectangleCertificate.tableProduct A (rowEnum (row t)) (colEnum (col t)) = true := by
    simpa [row,col,TensorRectangleCertificate.tableProduct] using fun i => yes i (t i)
  obtain ⟨i,zero⟩ := bad
  have neg : TensorRectangleCertificate.tableProduct A (rowEnum (rowEnum.symm x)) (colEnum (colEnum.symm y)) = false := by
    simp [TensorRectangleCertificate.tableProduct]
    exact ⟨i,zero⟩
  simpa only [Fintype.card_pi] using matching_or_bound row col ri ci all ⟨_,_,neg⟩ C hm rep

#print axioms tensor_matching_or_bound
#print axioms disjoint_samples

#print axioms input_certificate
end PEqualNP.MonotoneInputCertificate
