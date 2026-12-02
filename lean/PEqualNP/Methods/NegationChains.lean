import PEqualNP.Outside.V_meta_127519__k12

namespace PEqualNP.Methods.NegationChains

open PEqualNP.Outside.V_meta_127519__k12 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Four comparable input rows on which the output falls twice. -/
structure DropChain (tab : Nat) where
  p₀ : Fin 64
  p₁ : Fin 64
  p₂ : Fin 64
  p₃ : Fin 64
  step₀₁ : p₀.val &&& p₁.val = p₀.val
  step₁₂ : p₁.val &&& p₂.val = p₁.val
  step₂₃ : p₂.val &&& p₃.val = p₂.val
  bit₀ : tab.testBit p₀.val = true
  bit₁ : tab.testBit p₁.val = false
  bit₂ : tab.testBit p₂.val = true
  bit₃ : tab.testBit p₃.val = false

def DropChain.rows {tab} (chain : DropChain tab) : List (Fin 64) :=
  [chain.p₀, chain.p₁, chain.p₂, chain.p₃]

def truthTable (C : Circuit) : Nat := (evalWiresNat C.gates varTabs).getD C.output 0

lemma represents_table (C : Circuit) (legal : FanInTwo C) (x : Fin 6 → Bool) :
    C.eval (List.ofFn x) = fOf (truthTable C) x := by
  have hx := varTabs_ti x
  have hb := evalWiresNat_getD_bit C legal varTabs C.output (tableIndex x) hx.1
  have rows : varTabs.map (fun w => w.testBit (tableIndex x)) = List.ofFn x := by
    apply List.ext_getElem
    · simp [varTabs]
    · intro i hl _
      have hi : i < 6 := by simpa [varTabs] using hl
      have hiv : i < varTabs.length := by simpa [varTabs] using hi
      simp only [List.getElem_map, List.getElem_ofFn]
      simpa [List.getD, List.getElem?_eq_getElem hiv] using hx.2 ⟨i, hi⟩
  rw [rows] at hb
  exact hb.symm

def valueOn (pre : List Gate) (g : Gate) (p : Fin 64) : Bool :=
  g.op.eval (g.inputs.map fun i => ((⟨pre, 0⟩ : Circuit).wires (List.ofFn (row6 p.val))).getD i false)

def constantGate : Bool → Gate
  | false => ⟨.or, []⟩
  | true => ⟨.and, []⟩

/-- A NOT gate must vary on every two-drop chain when the circuit uses at most two NOT gates. -/
theorem negation_varies {tab : Nat} (chain : DropChain tab)
    (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x, C.eval (List.ofFn x) = fOf tab x)
    (budget : C.gates.countP isNotG ≤ 2)
    (pre : List Gate) (g : Gate) (post : List Gate)
    (atGate : C.gates = pre ++ g :: post) (neg : isNotG g = true) :
    ¬ ∃ v : Bool, ∀ p ∈ chain.rows, valueOn pre g p = v := by
  rintro ⟨v, frozen⟩
  let D : Circuit := ⟨pre ++ constantGate v :: post, C.output⟩
  have allowed : FanInTwo D := by
    intro q hq
    change q ∈ pre ++ constantGate v :: post at hq
    rcases List.mem_append.mp hq with hp | ht
    · exact legal q (atGate ▸ List.mem_append_left _ hp)
    · rcases List.mem_cons.mp ht with eq | hp
      · subst q
        cases v <;> simp [constantGate]
      · exact legal q (atGate ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  have transfer (p : Fin 64) (hp : p ∈ chain.rows) :
      (truthTable D).testBit p.val = tab.testBit p.val := by
    have old := computes (row6 p.val)
    have new := represents_table D allowed (row6 p.val)
    dsimp only [fOf] at old new
    rw [row6_ti p] at old new
    rw [← new, ← old]
    have h := frozen p hp
    change g.op.eval (g.inputs.map fun i => ((⟨pre, 0⟩ : Circuit).wires (List.ofFn (row6 p.val))).getD i false) = v at h
    simp only [Circuit.wires] at h
    simp only [Circuit.eval, Circuit.wires, D, atGate, List.foldl_append, List.foldl_cons]
    rw [h]
    cases v <;> rfl
  have needed := markov2_of_chain allowed (represents_table D allowed)
    chain.p₀.isLt chain.p₁.isLt chain.p₂.isLt chain.p₃.isLt
    chain.step₀₁ chain.step₁₂ chain.step₂₃
    ((transfer chain.p₀ (by simp [DropChain.rows])).trans chain.bit₀)
    ((transfer chain.p₁ (by simp [DropChain.rows])).trans chain.bit₁)
    ((transfer chain.p₂ (by simp [DropChain.rows])).trans chain.bit₂)
    ((transfer chain.p₃ (by simp [DropChain.rows])).trans chain.bit₃)
  have nc : isNotG (constantGate v) = false := by cases v <;> rfl
  change 2 ≤ (pre ++ constantGate v :: post).countP isNotG at needed
  rw [atGate] at budget
  simp only [List.countP_append, List.countP_cons, neg, nc, Bool.false_eq_true,
    ite_true, ite_false] at needed budget
  omega


lemma originalInput (gs : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    ((⟨gs, 0⟩ : Circuit).wires x).getD i false = x.getD i false := by
  unfold Circuit.wires
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp; omega)]
    simp only [List.getD, List.getElem?_append_left hi]

namespace Table4596679377998753786

def target : Nat := 4596679377998753786

/-- A witness chain with one raw coordinate held fixed, for each of the six coordinates. -/
def inputChain (i : Fin 6) : DropChain target :=
  match i.val with
  | 0 => ⟨1, 37, 39, 63, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | 1 => ⟨6, 14, 15, 31, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | 2 => ⟨4, 12, 13, 31, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | 3 => ⟨8, 12, 13, 31, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | 4 => ⟨17, 53, 55, 63, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | _ => ⟨4, 12, 13, 31, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma inputFixed : ∀ i : Fin 6, ∀ p ∈ (inputChain i).rows,
    row6 p.val i = row6 (inputChain i).p₀.val i := by decide +kernel

/-- No two-NOT realization of this table can use either NOT on an input wire. -/
theorem noRawNegation (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x, C.eval (List.ofFn x) = fOf target x)
    (budget : C.gates.countP isNotG ≤ 2) (pre post : List Gate)
    (i : Fin 6) (other : List Nat)
    (atGate : C.gates = pre ++ (⟨.not, i.val :: other⟩ : Gate) :: post) : False := by
  apply negation_varies (inputChain i) C legal computes budget pre _ post atGate (by rfl)
  refine ⟨!(row6 (inputChain i).p₀.val i), ?_⟩
  intro p hp
  simp only [valueOn, List.map_cons, GateOp.eval, List.headD_cons]
  rw [originalInput pre _ i.val (by simp)]
  have readInput : (List.ofFn (row6 p.val)).getD i.val false = row6 p.val i := by
    simp only [List.getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  rw [readInput, inputFixed i p hp]

end Table4596679377998753786

end PEqualNP.Methods.NegationChains
