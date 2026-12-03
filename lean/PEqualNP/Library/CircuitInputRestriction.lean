import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit

/-!
# Gate savings under input restrictions

Boolean words record values on a finite list of samples. Fixing an input to
zero makes an OR gate reading it free when the gate has at most two inputs.
Count each such gate once, including when two fixed inputs feed the same gate.

The Boolean word evaluator and reconstruction of binary circuits are adapted
from ChihweiLHBird's and odinfree's Apache-2.0 proofs in
open-goat/pequalnp-proofs (pull requests 146742 and 157483).
-/

namespace PEqualNP.CircuitInputRestriction
open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover

private def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

private theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

private theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
    (valid : Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step := gateBit k roots (valid g (by simp))
    have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]

private def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws

private inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
  | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)

private inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
  | base : Built roots 0 roots
  | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])

private theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

private theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)

private theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)

private theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

private theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

private theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

private theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩ := ih
    obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
    obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
    have oldLength := builtLength prior
    have different : i ≠ j := by
      intro same
      subst j
      have swap : a = b := v_i.symm.trans v_j
      have eqW : w = a := by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op : GateOp := if mode then .or else .and
    let g : Gate := ⟨op,[i,j]⟩
    let grown : Circuit := ⟨C.gates ++ [g],0⟩
    have evaluated : gateWord ws g = w := by
      have argI : ws.getD i 0 = a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ : ws.getD j 0 = b := by
        rw [List.getD_eq_getElem _ _ hj]
        exact v_j
      rw [equation]
      cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
        ite_false,ite_true,argI,argJ]
    refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

/-- Does this OR gate read at least one of the input wires fixed to zero? -/
def readsFixedZero (zero : Finset Nat) (g : Gate) : Bool :=
  match g.op with
  | .or => g.inputs.any fun i => decide (i ∈ zero)
  | _ => false

private theorem discounted_gate {p ws : List (BitVec width)} (zero : Finset Nat)
    (z : ∀ i ∈ zero, p.getD i 0 = 0) (h : ∀ w ∈ p, Available ws w)
    (g : Gate) (small : g.inputs.length ≤ 2) (hit : readsFixedZero zero g = true) :
    Available ws (gateWord p g) := by
  rcases g with ⟨op,l⟩
  cases op <;> try {simp [readsFixedZero] at hit}
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact Or.inl rfl
  · exact available_getD h a
  · simp only [readsFixedZero, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq] at hit
    rcases hit with ha | hb
    · change Available ws (p.getD a 0 ||| p.getD b 0)
      rw [z a ha, show (0 : BitVec width) ||| (p.getD b 0) = p.getD b 0 from BitVec.zero_or]
      exact available_getD h b
    · change Available ws (p.getD a 0 ||| p.getD b 0)
      rw [z b hb, show (p.getD a 0) ||| (0 : BitVec width) = p.getD a 0 from BitVec.or_zero]
      exact available_getD h a
  · simp at small

private theorem discounted_build {roots : List (BitVec width)} (gs : List Gate) (zero : Finset Nat)
    (small : ∀ g ∈ gs, g.inputs.length ≤ 2) (p ws : List (BitVec width)) (n : Nat)
    (valid : ∀ i ∈ zero, i < p.length ∧ p.getD i 0 = 0)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ k ys, k + gs.countP (readsFixedZero zero) ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n,ws,by simp,hb,h⟩
  | cons g gs ih =>
    let w := gateWord p g
    have after (i : Nat) (hi : i ∈ zero) : i < (p ++ [w]).length ∧ (p ++ [w]).getD i 0 = 0 := by
      obtain ⟨lt,eq⟩ := valid i hi
      refine ⟨by simp; omega, ?_⟩
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt] using eq
    have rest (q : Gate) (hq : q ∈ gs) := small q (List.mem_cons_of_mem _ hq)
    by_cases known : Available ws w
    · have keep : ∀ v ∈ p ++ [w], Available ws v := by
        intro v hv
        rcases List.mem_append.mp hv with old | new
        · exact h v old
        · exact List.mem_singleton.mp new ▸ known
      obtain ⟨k,ys,le,built,mem⟩ := ih rest _ _ _ after hb keep
      refine ⟨k,ys,?_,built,mem⟩
      cases e : readsFixedZero zero g <;> simp [e] <;> omega
    · have no : readsFixedZero zero g = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        exact known (discounted_gate zero (fun i hi => (valid i hi).2) h g (small g (by simp)) hit)
      have step := (gateWord_available h g).resolve_left known
      have keep : ∀ v ∈ p ++ [w], Available (ws ++ [w]) v := by
        intro v hv
        rcases List.mem_append.mp hv with old | fresh
        · exact available_append (h v old)
        · exact Or.inr (Or.inr (List.mem_append_right _ fresh))
      obtain ⟨k,ys,le,built,mem⟩ := ih rest _ _ _ after (.add hb step known) keep
      exact ⟨k,ys,by simp [no]; omega,built,mem⟩

/-- For a nonconstant target, a restriction eliminates at least one gate for
each original OR gate that reads a fixed-zero input. The new circuit may use a
smaller input alphabet. Every original input word must be available there or
constant. The result computes the exact restricted target on every sample. -/
theorem restrict_with_gate_savings (roots original : List (BitVec width)) (zero : Finset Nat)
    (sources : ∀ w ∈ original, w = 0 ∨ w = oneWord ∨ w ∈ roots)
    (fixed : ∀ i ∈ zero, i < original.length ∧ original.getD i 0 = 0)
    (C : Circuit) (mono : Monotone2 C) (target : BitVec width) (proper : target ≠ 0 ∧ target ≠ oneWord)
    (correct : ∀ i : Fin width, C.eval (original.map (readBit i.val)) = readBit i.val target) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack roots.length D ∧
      D.size + C.gates.countP (readsFixedZero zero) ≤ C.size ∧
      ∀ i : Fin width, D.eval (roots.map (readBit i.val)) = readBit i.val target := by
  have output : (wordRun C.gates original).getD C.output 0 = target := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change readBit i ((wordRun C.gates original).getD C.output 0) = readBit i target
    rw [read_getD, wordRunBit C.gates ⟨i,hi⟩ original mono]
    exact correct ⟨i,hi⟩
  obtain ⟨k,ys,budget,build,available⟩ := discounted_build C.gates zero (fun g hg => (mono g hg).2)
    original roots 0 fixed .base sources
  have member : target ∈ ys := by
    have ha := available_getD available C.output
    rw [output] at ha
    exact (ha.resolve_left proper.1).resolve_left proper.2
  obtain ⟨idx,inside,atTarget⟩ := List.getElem_of_mem member
  obtain ⟨B,length,evaluates,hm,binary⟩ := realizeBuilt build
  let D : Circuit := ⟨B.gates,idx⟩
  refine ⟨D,hm,?_,?_,?_⟩
  · intro j hj t ht
    obtain ⟨a,b,eq,ha,hb,_⟩ := binary j hj
    change t ∈ (gateAt B j).inputs at ht
    rw [eq] at ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ha
    · exact List.mem_singleton.mp h ▸ hb
  · change B.gates.length + _ ≤ _
    simpa [length, Circuit.size] using budget
  · intro i
    change (run B.gates (roots.map (readBit i.val))).getD idx false = _
    rw [← wordRunBit B.gates i roots hm, ← read_getD, evaluates, List.getD_eq_getElem _ _ inside, atTarget]

#print axioms restrict_with_gate_savings
end PEqualNP.CircuitInputRestriction
