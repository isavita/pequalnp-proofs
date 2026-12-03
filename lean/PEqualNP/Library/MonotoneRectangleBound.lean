import PEqualNP.Defs.Represents
import PEqualNP.Library.TensorRectangleCertificate

/-!
# Rectangle covers from monotone circuits on one-hot inputs

Fix a desired output value. An OR gate producing true or an AND gate producing
false has a parent with that value. Guess its index once for each such gate.
For fixed guesses, the cells they certify form a rectangle. Repeated uses of
a gate share its guess. The construction includes empty gates, missing wires,
and an output pointing directly to an input.
-/

namespace PEqualNP.MonotoneRectangleBound
open CircuitLowerBounds MetaComplexity TensorRectangleCertificate

/-- For false outputs we count AND gates. For true outputs we count OR gates. -/
def branches (value : Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => !value
  | .or => value
  | _ => false

def gateCount (value : Bool) (C : Circuit) : ℕ := C.gates.countP (branches value)

private structure Rect (X Y : Type*) where
  left : Set X
  right : Set Y

private def Rect.holds {X Y} (r : Rect X Y) (x : X) (y : Y) : Prop :=
  x ∈ r.left ∧ y ∈ r.right

private def constant {X Y} (v : Bool) : Rect X Y := ⟨if v then Set.univ else ∅, Set.univ⟩

private theorem constant_holds {X Y} {x : X} {y : Y} {v : Bool} :
    (constant v).holds x y ↔ v = true := by cases v <;> simp [constant, Rect.holds]

private def meet {X Y} (a b : Rect X Y) : Rect X Y :=
  ⟨a.left ∩ b.left, a.right ∩ b.right⟩

private def meetAll {X Y} (l : List (Rect X Y)) : Rect X Y :=
  l.foldr meet (constant true)

private theorem meetAll_holds {X Y} (l : List (Rect X Y)) (x : X) (y : Y) :
    (meetAll l).holds x y ↔ ∀ r ∈ l, r.holds x y := by
  induction l with
  | nil => simp [meetAll, constant_holds]
  | cons a l ih =>
    change (meet a (meetAll l)).holds x y ↔ _
    have both (a b : Rect X Y) : (meet a b).holds x y ↔ a.holds x y ∧ b.holds x y := by
      simp only [meet, Rect.holds, Set.mem_inter_iff]
      tauto
    simp [both, ih]

private def pick {X Y} (coin : Bool) : List (Rect X Y) → Rect X Y
  | [] => constant false
  | [r] => r
  | a :: b :: _ => if coin then b else a

private theorem pick_sound {X Y} (coin : Bool) (l : List (Rect X Y)) (x : X) (y : Y)
    (h : (pick coin l).holds x y) : ∃ r ∈ l, r.holds x y := by
  cases l with
  | nil => simp [pick, constant_holds] at h
  | cons a l =>
    cases l with
    | nil => exact ⟨a, by simp, h⟩
    | cons b tail =>
      cases coin
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩

private theorem pick_complete {X Y} (l : List (Rect X Y)) (x : X) (y : Y)
    (small : l.length ≤ 2) : ∃ coin, (pick coin l).holds x y ↔ ∃ r ∈ l, r.holds x y := by
  classical
  cases l with
  | nil => exact ⟨false, by simp [pick, constant_holds]⟩
  | cons a l =>
    cases l with
    | nil => exact ⟨false, by simp [pick]⟩
    | cons b tail =>
      cases tail with
      | nil =>
        by_cases h : a.holds x y
        · exact ⟨false, by simp [pick, h]⟩
        · exact ⟨true, by simp [pick, h]⟩
      | cons c tail => simp at small

private def nextRect {X Y} (p : Bool) (g : Gate) (st : List (Rect X Y)) (coin : Bool) :
    Rect X Y :=
  let args := g.inputs.map fun i => st.getD i (constant (!p))
  if branches p g then pick coin args else meetAll args

private theorem related_getD {A B : Type*} {R : A → B → Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ R as bs) {da db} (defaults : R da db) (i : Nat) :
    R (as.getD i da) (bs.getD i db) := by
  induction h generalizing i with
  | nil => simpa using defaults
  | cons ha _ ih => cases i with
    | zero => exact ha
    | succ i => exact ih i

private theorem gate_value {p : Bool} {g : Gate}
    (op : g.op = .and ∨ g.op = .or) (vals : List Bool) :
    g.op.eval vals = p ↔
      (if branches p g then ∃ b ∈ vals, b = p else ∀ b ∈ vals, b = p) := by
  rcases op with h | h <;> cases p <;>
    simp [branches, h, GateOp.eval, List.all_eq_true, List.any_eq_true]

private theorem next_sound {X Y} {p : Bool} {x : X} {y : Y} {st : List (Rect X Y)}
    {w : List Bool} (h : List.Forall₂ (fun r b => r.holds x y → b = p) st w)
    (g : Gate) (op : g.op = .and ∨ g.op = .or) (coin : Bool)
    (yes : (nextRect p g st coin).holds x y) :
    g.op.eval (g.inputs.map (fun i => w.getD i false)) = p := by
  have each (i : Nat) : (st.getD i (constant (!p))).holds x y → w.getD i false = p :=
    related_getD h (by cases p <;> simp [constant_holds]) i
  rw [gate_value op]
  cases hb : branches p g with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_map]
    have all := (meetAll_holds (g.inputs.map fun i => st.getD i (constant (!p))) x y).mp (by simpa only [nextRect, hb, Bool.false_eq_true, ↓reduceIte] using yes)
    exact fun i hi => each i (all _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  | true =>
    simp only [↓reduceIte]
    obtain ⟨_, mem, hold⟩ := pick_sound coin (g.inputs.map fun i => st.getD i (constant (!p)))
      x y (by simpa [nextRect, hb] using yes)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, each i hold⟩

private theorem next_complete {X Y} {p : Bool} {x : X} {y : Y} {st : List (Rect X Y)}
    {w : List Bool} (h : List.Forall₂ (fun r b => r.holds x y ↔ b = p) st w)
    (g : Gate) (op : g.op = .and ∨ g.op = .or) (small : g.inputs.length ≤ 2) :
    ∃ coin, (branches p g = false → coin = false) ∧
      ((nextRect p g st coin).holds x y ↔ g.op.eval (g.inputs.map (fun i => w.getD i false)) = p) := by
  have each (i : Nat) : (st.getD i (constant (!p))).holds x y ↔ w.getD i false = p :=
    related_getD h (by cases p <;> simp [constant_holds]) i
  let args := g.inputs.map fun i => st.getD i (constant (!p))
  cases hb : branches p g with
  | false =>
    refine ⟨false, fun _ => rfl, ?_⟩
    simp only [nextRect, hb, Bool.false_eq_true, ↓reduceIte, meetAll_holds, List.forall_mem_map,
      gate_value op, each]
  | true =>
    obtain ⟨coin, pickOk⟩ := pick_complete args x y (by simpa [args] using small)
    refine ⟨coin, by simp, ?_⟩
    change (if branches p g then pick coin args else meetAll args).holds x y ↔ _
    rw [ite_eq_left hb, pickOk, gate_value op, ite_eq_left hb]
    constructor
    · rintro ⟨r, mem, yes⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, (each i).mp yes⟩
    · rintro ⟨b, mem, eq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, (each i).mpr eq⟩

private def outputs {X Y} (p : Bool) (out : Nat) :
    List Gate → List (Rect X Y) → List (Rect X Y)
  | [], st => [st.getD out (constant (!p))]
  | g :: gs, st =>
    let left := outputs p out gs (st ++ [nextRect p g st false])
    if branches p g then left ++ outputs p out gs (st ++ [nextRect p g st true]) else left

private theorem outputs_length {X Y} (p : Bool) (out : Nat) (gs : List Gate) (st : List (Rect X Y)) :
    (outputs p out gs st).length = 2 ^ gs.countP (branches p) := by
  induction gs generalizing st with
  | nil => simp [outputs]
  | cons g gs ih =>
    cases hb : branches p g <;> simp [outputs, hb, ih, pow_succ, Nat.mul_two]

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]) w

private abbrev Good (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

private theorem outputs_sound {X Y} {p : Bool} (out : Nat) (gs : List Gate) (ok : ∀ g ∈ gs, Good g)
    {x : X} {y : Y} {st : List (Rect X Y)} {w : List Bool}
    (h : List.Forall₂ (fun r b => r.holds x y → b = p) st w) (r : Rect X Y)
    (mem : r ∈ outputs p out gs st) (yes : r.holds x y) : (evalGates gs w).getD out false = p := by
  induction gs generalizing st w with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    exact related_getD h (by cases p <;> simp [constant_holds]) out yes
  | cons g gs ih =>
    have first := ok g (by simp)
    have rest (g' : Gate) (hg : g' ∈ gs) := ok g' (List.mem_cons_of_mem _ hg)
    have use (c : Bool) (m : r ∈ outputs p out gs (st ++ [nextRect p g st c])) :
        (evalGates (g :: gs) w).getD out false = p :=
      ih rest (List.rel_append h (.cons (next_sound h _ first.1 c) .nil)) m
    cases hb : branches p g
    · exact use false (by simpa [outputs, hb] using mem)
    · simp only [outputs, hb, ↓reduceIte, List.mem_append] at mem
      exact mem.elim (use false) (use true)

private theorem outputs_complete {X Y} {p : Bool} (out : Nat) (gs : List Gate) (ok : ∀ g ∈ gs, Good g)
    {x : X} {y : Y} {st : List (Rect X Y)} {w : List Bool}
    (h : List.Forall₂ (fun r b => r.holds x y ↔ b = p) st w) :
    ∃ r ∈ outputs p out gs st, r.holds x y ↔ (evalGates gs w).getD out false = p := by
  induction gs generalizing st w with
  | nil =>
    exact ⟨_, List.mem_singleton_self _, related_getD h (by cases p <;> simp [constant_holds]) out⟩
  | cons g gs ih =>
    have first := ok g (by simp)
    obtain ⟨c, normal, eq⟩ := next_complete h g first.1 first.2
    obtain ⟨r, mem, hold⟩ := ih (fun g' hg => ok g' (List.mem_cons_of_mem _ hg)) (List.rel_append h (.cons eq .nil))
    refine ⟨r, ?_, hold⟩
    cases hb : branches p g
    · simpa [outputs, hb, normal hb] using mem
    · simp only [outputs, hb, ↓reduceIte]
      cases c
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem

private def rowRect {n m : Nat} (p : Bool) (i : Fin n) : Rect (Fin n) (Fin m) :=
  ⟨{x | decide (i = x) = p}, Set.univ⟩

private def colRect {n m : Nat} (p : Bool) (j : Fin m) : Rect (Fin n) (Fin m) :=
  ⟨Set.univ, {y | decide (j = y) = p}⟩

private def inputRects (p : Bool) (n m : Nat) : List (Rect (Fin n) (Fin m)) :=
  List.ofFn (rowRect p) ++ List.ofFn (colRect p)

private theorem input_exact {n m : Nat} (p : Bool) (x : Fin n) (y : Fin m) :
    List.Forall₂ (fun (r : Rect (Fin n) (Fin m)) b => r.holds x y ↔ b = p)
      (inputRects p n m) (Represents.oneEach x y) := by
  apply List.rel_append
  · apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hi'
    simp [Rect.holds, rowRect]
  · apply List.forall₂_of_length_eq_of_get (by simp)
    intro j hj hj'
    simp [Rect.holds, colRect]

/-- The cells with output `p` admit a cover by `2^k` rectangles. Here `k` counts
OR gates for accepted cells and AND gates for rejected cells. Each circuit gate
is counted once regardless of its fanout. -/
theorem circuit_rectangle_cover {n m : Nat} (C : Circuit) (hm : Monotone2 C)
    {A : Fin n → Fin m → Bool} (rep : Represents.Represents A C) (p : Bool) :
    ∃ (left : Fin (2 ^ gateCount p C) → Set (Fin n)) (right : Fin (2 ^ gateCount p C) → Set (Fin m)),
      Covers (fun x y => A x y == p) left right := by
  let ls := outputs p C.output C.gates (inputRects p n m)
  have len : ls.length = 2 ^ gateCount p C := outputs_length ..
  let index (j : Fin (2 ^ gateCount p C)) : Fin ls.length := Fin.cast len.symm j
  refine ⟨fun j => (ls[index j]).left, fun j => (ls[index j]).right, ?_⟩
  have good (g : Gate) (hg : g ∈ C.gates) : Good g := by
    simpa only [Good, Set.mem_insert_iff, Set.mem_singleton_iff] using hm g hg
  intro x y
  rw [beq_iff_eq, ← rep x y]
  change (evalGates C.gates (Represents.oneEach x y)).getD C.output false = p ↔ _
  constructor
  · intro value
    obtain ⟨r, mem, eq⟩ := outputs_complete C.output C.gates good (input_exact p x y)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨Fin.cast len j, (eq.mpr value)⟩
  · rintro ⟨j, yes⟩
    exact outputs_sound C.output C.gates good ((input_exact p x y).imp fun _ _ eq => eq.mp)
      _ (List.getElem_mem _) yes

/-- A certified cover number gives a gate lower bound in any enumeration of the
row and column alphabets. The represented table is the indicator that the given
table equals `p`. -/
theorem gate_bound_of_cover_number {X Y : Type*} {n m q : Nat} (A : X → Y → Bool)
    (price : HasCoverNumber A q) (row : Fin n ≃ X) (col : Fin m ≃ Y)
    (C : Circuit) (hm : Monotone2 C) (p : Bool)
    (rep : Represents.Represents (fun i j => A (row i) (col j) == p) C) :
    q ≤ 2 ^ gateCount p C := by
  obtain ⟨left, right, cover⟩ := circuit_rectangle_cover C hm rep p
  apply price.2 _ (fun j => row.symm ⁻¹' left j) (fun j => col.symm ⁻¹' right j)
  intro x y
  have h := cover (row.symm x) (col.symm y)
  cases p <;> simpa using h

/-- Independent factors with matching rectangle covers and fooling sets give a
multiplicative lower bound on the number of possible gate choices. -/
theorem tensor_gate_bound {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → Bool) (q : I → Nat)
    (cert : ∀ i, RectangleCertificate (A i) (q i)) {n m : Nat}
    (row : Fin n ≃ (∀ i, X i)) (col : Fin m ≃ (∀ i, Y i))
    (C : Circuit) (hm : Monotone2 C) (p : Bool)
    (rep : Represents.Represents (fun i j => tableProduct A (row i) (col j) == p) C) :
    (∏ i, q i) ≤ 2 ^ gateCount p C :=
  gate_bound_of_cover_number _ ((tensorProduct_certificates ℚ A).2 q cert) row col C hm p rep

#print axioms tensor_gate_bound
#print axioms gate_bound_of_cover_number
#print axioms circuit_rectangle_cover
end PEqualNP.MonotoneRectangleBound
