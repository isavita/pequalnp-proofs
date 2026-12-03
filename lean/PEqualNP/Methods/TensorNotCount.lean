import PEqualNP.Outside.L_clb_062
import PEqualNP.MetaComplexity.Helpers.RepReads

/-! A drop and recovery inside one block can be repeated across independent
copies of a Boolean function. Markov's chain bound then counts the NOT gates
needed by a circuit for their conjunction. -/

namespace PEqualNP.Methods.TensorNotCount

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Outside.L_clb_062_aux

/-- Concatenate the input wires of independent copies, one block per copy. -/
def input {t n : ℕ} (blocks : Fin t → Fin n → Bool) : List Bool :=
  List.ofFn fun i : Fin (t * n) => blocks (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- All copies must accept. -/
def tensorAnd {n t : ℕ} (f : (Fin n → Bool) → Bool) (blocks : Fin t → Fin n → Bool) : Bool :=
  decide (∀ i, f (blocks i) = true)

private def point {n : ℕ} (a b c d : Fin n → Bool) (t s i : ℕ) : Fin n → Bool :=
  if s ≤ 2 * i then a else if s ≤ 2 * i + 1 then b else if s ≤ 2 * t then c else d

private theorem point_mono {n t s u i : ℕ} {a b c d : Fin n → Bool}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hs : s ≤ u) :
    point a b c d t s i ≤ point a b c d t u i := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  unfold point
  split_ifs <;> first | exact le_rfl | assumption | omega

private theorem even_accepts {n t k : ℕ} (hk : k ≤ t) {f : (Fin n → Bool) → Bool}
    (a b c d : Fin n → Bool) (fa : f a = true) (fc : f c = true) :
    tensorAnd f (fun i : Fin t => point a b c d t (2 * k) i.val) = true := by
  apply decide_eq_true
  intro i
  change f (point a b c d t (2*k) i.val) = true
  by_cases h : k ≤ i.val
  · simpa only [point, ite_eq_left (show 2*k ≤ 2*i.val by omega)] using fa
  · simpa only [point, ite_eq_right (show ¬ 2*k ≤ 2*i.val by omega),
      ite_eq_right (show ¬ 2*k ≤ 2*i.val+1 by omega), ite_eq_left (show 2*k ≤ 2*t by omega)] using fc

private theorem odd_rejects {n t k : ℕ} (ht : 0 < t) (hk : k ≤ t) {f : (Fin n → Bool) → Bool}
    (a b c d : Fin n → Bool) (fb : f b = false) (fd : f d = false) :
    tensorAnd f (fun i : Fin t => point a b c d t (2 * k + 1) i.val) = false := by
  apply decide_eq_false
  intro yes
  by_cases hi : k < t
  · have value := yes ⟨k,hi⟩
    simp [point,fb] at value
  · have equal : k = t := by omega
    subst k
    have value := yes ⟨0,ht⟩
    have h0 : ¬ 2 * t + 1 ≤ 0 := by omega
    have h1 : ¬ 2 * t + 1 ≤ 1 := by omega
    simp [point,h0,h1,fd] at value

/-- Given an increasing four-point chain with values true, false, true, false,
the AND of t independent copies admits a chain with t + 1 downward steps.
Markov's bound on those steps gives the stated lower bound on the NOT count. -/
theorem tensor_not_bound {n t : ℕ} (ht : 0 < t) (f : (Fin n → Bool) → Bool)
    (a b c d : Fin n → Bool) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (fa : f a = true) (fb : f b = false) (fc : f c = true) (fd : f d = false)
    (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t + 2 ≤ 2 ^ notCount C := by
  let L := 2 * t + 1
  let path (s : ℕ) (i : Fin t) := point a b c d t s i.val
  let xs (s : Fin (L + 1)) := input (path s.val)
  have lengths (s : Fin (L + 1)) : (xs s).length = t * n := by simp [xs,input]
  have rises (s : Fin L) (w : ℕ) (hw : w < t*n) :
      (xs s.castSucc).getD w false = true → (xs s.succ).getD w false = true := by
    let v : Fin (t*n) := ⟨w,hw⟩
    let ij : Fin t × Fin n := finProdFinEquiv.symm v
    have step := point_mono (t := t) (i := ij.1.val) hab hbc hcd (Nat.le_succ s.val) ij.2
    simpa [xs,input,path,ij,v,List.getD,List.getElem?_eq_getElem,hw] using (Bool.le_iff_imp.mp step)
  have legal' : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := legal
  have bound := markov_drops_bound xs lengths rises C.gates legal'
  let times (i : Fin (t+1)) : Fin L := ⟨2*i.val,by dsimp [L]; omega⟩
  have distinct : Function.Injective times := by
    intro i j h
    have eq := congrArg Fin.val h
    change 2*i.val = 2*j.val at eq
    exact Fin.ext (by omega)
  have inside : Finset.univ.image times ⊆ drops (I := t*n) xs C.gates := by
    intro k mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    have ind : i.val ≤ t := by omega
    have yes : C.eval (xs (times i).castSucc) = true :=
      (computes (path (2*i.val))).trans (even_accepts ind a b c d fa fc)
    have no : C.eval (xs (times i).succ) = false :=
      (computes (path (2*i.val+1))).trans (odd_rejects ht ind a b c d fb fd)
    have existsWire : C.output < t*n+C.gates.length := by
      by_contra! gone
      have gone' : (evalWires C.gates (xs (times i).castSucc)).length ≤ C.output := by
        rwa [evalWires_length, lengths]
      have off := getD_of_le _ false gone'
      change (evalWires C.gates _).getD C.output false = true at yes
      exact Bool.noConfusion (yes.symm.trans off)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.output, existsWire, yes, no⟩
  have many := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin] at many
  change _ ≤ 2 ^ notCount C at bound
  omega

/-- The six-bit desk function as a Boolean function on its input wires. -/
def deskTable (x : Fin 6 → Bool) : Bool := (4596679377998753786 : ℕ).testBit (tableIndex x)

private def row (v : ℕ) (j : Fin 6) : Bool := v.testBit j.val

/-- For t positive, a circuit computing the AND of t independent copies of
desk table 4596679377998753786 uses k NOT gates with 2^k at least t + 2. -/
theorem sixInput_tensor_not_bound {t : ℕ} (ht : 0 < t) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin 6 → Bool, C.eval (input blocks) = tensorAnd deskTable blocks) :
    t + 2 ≤ 2 ^ notCount C := by
  apply tensor_not_bound ht deskTable (row 1) (row 53) (row 55) (row 63) <;>
    first | exact legal | exact computes | decide +kernel

open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.RepReads
attribute [local instance] lineDegreeGateOpDecEq

private def used (g : Gate) : List ℕ := if g.op = .not then g.inputs.take 1 else g.inputs
private def charge (g : Gate) : ℕ := if g.op = .not then 0 else 1
private def otherGates (gs : List Gate) : ℕ := (gs.map charge).sum

private theorem used_size (g : Gate) (h : g.inputs.length ≤ 2) :
    (used g).length ≤ 1 + charge g := by
  by_cases hg : g.op = .not
  · simp [used,charge,hg]
  · simpa [used,charge,hg] using h

private theorem depends_on_used (g : Gate) (X Y : ℕ → Bool) (agree : ∀ w ∈ used g, X w = Y w) :
    g.op.eval (g.inputs.map X) = g.op.eval (g.inputs.map Y) := by
  obtain ⟨op,ws⟩ := g
  by_cases h : op = .not
  · subst op
    cases ws with
    | nil => rfl
    | cons w ws =>
      have eq := agree w (by simp [used])
      simpa [GateOp.eval] using congrArg Bool.not eq
  · apply congrArg op.eval
    exact List.map_congr_left (fun w hw => agree w (by simpa [used,h] using hw))

private theorem otherGates_snoc (gs : List Gate) (g : Gate) :
    otherGates (gs ++ [g]) = otherGates gs + charge g := by simp [otherGates]

private theorem gate_total (C : Circuit) : otherGates C.gates + notCount C = C.size := by
  rcases C with ⟨gs,o⟩
  change (gs.map charge).sum + (gs.filter fun g => decide (g.op = GateOp.not)).length = gs.length
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.op = .not <;> simp [charge,h] <;> omega

/-- Trace a finite set of required wires backwards. A NOT reads only its first
operand and can replace one required wire by at most one earlier wire. -/
private theorem support_size (n : ℕ) (gs : List Gate) (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ S : Finset ℕ, S.card ≤ N.card + otherGates gs ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N,by simp [otherGates],fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have sub := fun a (h : a ∈ gs) => fan a (List.mem_append_left _ h)
    by_cases active : n + gs.length ∈ N
    · obtain ⟨S,card,agree⟩ := ih sub (N.erase (n+gs.length) ∪ (used g).toFinset)
      refine ⟨S, ?_, fun x y hx hy h i hi => ?_⟩
      · have hu := Finset.card_union_le (N.erase (n+gs.length)) (used g).toFinset
        have he := Finset.card_erase_of_mem active
        have hp := Finset.card_pos.mpr ⟨_,active⟩
        have hl := List.toFinset_card_le (used g)
        have hb := used_size g (fan g (by simp))
        rw [otherGates_snoc]
        omega
      · have old := agree x y hx hy h
        rw [wiresFrom_snoc,wiresFrom_snoc,getD_snoc,getD_snoc,length_wiresFrom,length_wiresFrom,hx,hy]
        split_ifs with eq
        · exact depends_on_used g _ _ (fun w hw => old w (Finset.mem_union_right _ (List.mem_toFinset.mpr hw)))
        · exact old i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hi⟩))
    · obtain ⟨S,card,agree⟩ := ih sub N
      refine ⟨S,by rw [otherGates_snoc]; omega,fun x y hx hy h i hi => ?_⟩
      have different : i ≠ n + gs.length := fun eq => active (eq ▸ hi)
      rw [wiresFrom_snoc,wiresFrom_snoc,getD_snoc,getD_snoc,length_wiresFrom,length_wiresFrom,hx,hy,
        ite_eq_right different,ite_eq_right different]
      exact agree x y hx hy h i hi

/-- Every base variable admits a one-bit change from an accepting input to a
rejecting input. -/
def AllEssential {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ j : Fin n, ∃ x y : Fin n → Bool, f x = true ∧ f y = false ∧ ∀ k, k ≠ j → x k = y k

private theorem all_inputs_cost {t n : ℕ} (f : (Fin n → Bool) → Bool) (base : Fin n → Bool)
    (accept : f base = true) (essential : AllEssential f) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t*n ≤ 1 + otherGates C.gates := by
  obtain ⟨S,card,agree⟩ := support_size (t*n) C.gates (fun g hg => (legal g hg).2) {C.output}
  have includes : Finset.range (t*n) ⊆ S := by
    intro w hw
    by_contra absent
    let v : Fin (t*n) := ⟨w,Finset.mem_range.mp hw⟩
    let target : Fin t × Fin n := finProdFinEquiv.symm v
    obtain ⟨x,y,fx,fy,rest⟩ := essential target.2
    let X (j : Fin t) := if j = target.1 then x else base
    let Y (j : Fin t) := if j = target.1 then y else base
    have yes : tensorAnd f X = true := by
      apply decide_eq_true
      intro j
      by_cases h : j = target.1 <;> simp [X,h,fx,accept]
    have no : tensorAnd f Y = false := by
      apply decide_eq_false
      intro h
      have bad := h target.1
      simp [Y,fy] at bad
    have matchOn (i : ℕ) (hi : i ∈ S) : (input X).getD i false = (input Y).getD i false := by
      by_cases lt : i < t*n
      · let vi : Fin (t*n) := ⟨i,lt⟩
        let p : Fin t × Fin n := finProdFinEquiv.symm vi
        have eq : X p.1 p.2 = Y p.1 p.2 := by
          by_cases same : p.1 = target.1
          · have different : p.2 ≠ target.2 := by
              intro h
              have eq : p = target := Prod.ext same h
              have veq : vi = v := finProdFinEquiv.symm.injective eq
              have index : i = w := congrArg Fin.val veq
              exact absent (index ▸ hi)
            simp [X,Y,same,rest p.2 different]
          · simp [X,Y,same]
        simpa [input,p,vi,List.getD,List.getElem?_eq_getElem,lt] using eq
      · rw [List.getD_eq_default _ _ (by simpa [input] using Nat.le_of_not_gt lt),
          List.getD_eq_default _ _ (by simpa [input] using Nat.le_of_not_gt lt)]
    have same : C.eval (input X) = C.eval (input Y) :=
      agree _ _ (by simp [input]) (by simp [input]) matchOn _ (Finset.mem_singleton_self _)
    rw [computes, computes, yes, no] at same
    contradiction
  have lower := Finset.card_le_card includes
  simpa only [Finset.card_range, Finset.card_singleton] using lower.trans card

/-- For a conjunction that depends on every input in every block, wiring those
inputs costs binary gates in addition to the circuit's NOT gates. -/
theorem tensor_support_not_bound {t n : ℕ} (f : (Fin n → Bool) → Bool)
    (base : Fin n → Bool) (accept : f base = true) (essential : AllEssential f)
    (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t*n + notCount C ≤ C.size+1 := by
  have support := all_inputs_cost f base accept essential C legal computes
  have total := gate_total C
  omega

/-- For each positive number of copies, the cost of connecting their essential
inputs adds to the forced number of inversions. -/
theorem tensor_size_bound {n t : ℕ} (ht : 0 < t) (f : (Fin n → Bool) → Bool)
    (sensitive : AllEssential f) (a b c d : Fin n → Bool) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (fa : f a = true) (fb : f b = false) (fc : f c = true) (fd : f d = false)
    (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t*n + Nat.clog 2 (t+2) ≤ C.size + 1 := by
  have nonNot := all_inputs_cost f a fa sensitive C legal computes
  have neg := Nat.clog_le_of_le_pow (tensor_not_bound ht f a b c d hab hbc hcd fa fb fc fd C legal computes)
  have size := gate_total C
  omega

private def yesRow : Fin 6 → ℕ := ![1,28,4,4,15,4]
private def noRow : Fin 6 → ℕ := ![0,30,0,12,31,36]

private theorem desk_essential : AllEssential deskTable := by
  have cert : ∀ j : Fin 6, deskTable (row (yesRow j)) = true ∧ deskTable (row (noRow j)) = false ∧
      ∀ k, k ≠ j → row (yesRow j) k = row (noRow j) k := by decide +kernel
  exact fun j => ⟨row (yesRow j),row (noRow j),cert j⟩

/-- A fan-in-two circuit for t independent copies of this table, with one
ordinary six-bit input block per copy, needs at least 6t - 1 + ⌈log₂(t+2)⌉ gates. -/
theorem sixInput_tensor_size_bound {t : ℕ} (ht : 0 < t) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin 6 → Bool, C.eval (input blocks) = tensorAnd deskTable blocks) :
    6*t + Nat.clog 2 (t+2) ≤ C.size + 1 := by
  rw [Nat.mul_comm 6 t]
  apply tensor_size_bound ht deskTable desk_essential (row 1) (row 53) (row 55) (row 63) <;>
    first | exact legal | exact computes | decide +kernel

/-- An essential input has two assignments that differ only there and on which
the function gives different outputs. -/
def EssentialAt {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) : Prop :=
  ∃ x y : Fin n → Bool, f x = true ∧ f y = false ∧ ∀ k, k ≠ j → x k = y k

/-- Connecting a set of essential inputs takes a binary gate for each input
after the first. Inversions count separately, even when gates are shared. -/
theorem essential_wire_bound {n : ℕ} (f : (Fin n → Bool) → Bool) (E : Finset (Fin n))
    (active : ∀ j ∈ E, EssentialAt f j) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x, C.eval (List.ofFn x) = f x) :
    E.card + notCount C ≤ C.size + 1 := by
  obtain ⟨S,card,agree⟩ := support_size n C.gates (fun g hg => (legal g hg).2) {C.output}
  have subset : E.image Fin.val ⊆ S := by
    rintro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    by_contra absent
    obtain ⟨x,y,accepted,rejected,rest⟩ := active j hj
    have reads (i : ℕ) (hi : i ∈ S) :
        (List.ofFn x).getD i false = (List.ofFn y).getD i false := by
      by_cases h : i < n
      · have different : (⟨i,h⟩ : Fin n) ≠ j := fun eq =>
          absent ((congrArg Fin.val eq) ▸ hi)
        simpa [List.getD,List.getElem?_eq_getElem,h] using rest ⟨i,h⟩ different
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
            List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]
    have eq : C.eval (List.ofFn x) = C.eval (List.ofFn y) :=
      agree _ _ (by simp) (by simp) reads _ (Finset.mem_singleton_self _)
    rw [computes,computes,accepted,rejected] at eq
    contradiction
  have bound := (Finset.card_le_card subset).trans card
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_singleton] at bound
  have total := gate_total C
  omega

end PEqualNP.Methods.TensorNotCount
