import SignedRectangles
import GridMarkov

namespace PEqualNP.Outside.V_meta_124687__k15
open Signed

private theorem only_wire {m t : ℕ} {s : Finset ℕ} (tiles : SignedRectangles m t s) {p n w : ℕ}
    (mp : m.testBit p = true) (mn : m.testBit n = true) (tp : t.testBit p = true)
    (tn : t.testBit n = false)
    (unique : ∀ u ∈ s, u.testBit p ≠ u.testBit n → u = w) :
    tiles.row p w ∧ tiles.col n w := by
  obtain ⟨u,⟨hr,hc⟩,_⟩ := tiles.cell mp mn tp tn
  have pos := tiles.row_ok hr
  have neg := tiles.col_ok hc
  have diff : u.testBit p ≠ u.testBit n := by
    intro eq
    have same := pos.2
    rw [eq, neg.2] at same
    contradiction
  exact unique u pos.1 diff ▸ ⟨hr,hc⟩

def obstructionWires : Finset ℕ := {67679031423,5352997124,4095,258048,2181570690,8726282760,17452565520,34905131040,1107038335}

private theorem monotone_impossible (steps : ℕ) :
    ¬ build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL steps 0 obstructionWires := by
  intro run
  have ordered : Ordered 0 1 obstructionWires := by
    unfold Ordered Rises
    decide +kernel
  have rises := monotone_rises run ordered
  exact (by unfold Rises; decide +kernel : ¬ Rises 0 1 TARGET_FULL) rises

theorem impossible_signed_suffix {zs : List ℕ} (length : zs.length ≤ 9) :
    ¬ liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 zs obstructionWires := by
  intro run
  obtain ⟨tiles⟩ := signed_rectangles_required (k := 9) run length
    (by decide +kernel) (monotone_impossible _)
  have ra := only_wire tiles (p := 26) (n := 8) (w := 4095) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have ca := only_wire tiles (p := 22) (n := 4) (w := 4095) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have rb := only_wire tiles (p := 26) (n := 28) (w := 17452565520) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have cb := only_wire tiles (p := 6) (n := 4) (w := 17452565520) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨label, _, unique⟩ := tiles.cell (i := 26) (j := 4) (by decide) (by decide) (by decide) (by decide)
  have equal : (4095 : ℕ) = 17452565520 := (unique _ ⟨ra.1,ca.2⟩).trans (unique _ ⟨rb.1,cb.2⟩).symm
  contradiction

private def chosenChild (k z : ℕ) (needed : Finset ℕ) (state : St) : Option St :=
  (kidsLB CELL_FULL fullComparisons 0 k state).find? (fun child =>
    child.ls == z && decide ((child.ws.map W.tt).toFinset = needed))

def afterFive : Option St := do
  let initial := initialWireSet 4095
  let s1 ← chosenChild 13 4095 {63,4095,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040,67645734912} initial
  let s2 ← chosenChild 12 1107038273 {63,4095,258048,1056964608,1107038273,2181570690,4363141380,8726282760,17452565520,34905131040,67645734912} s1
  let s3 ← chosenChild 11 1107038335 {4095,258048,1056964608,1107038335,2181570690,4363141380,8726282760,17452565520,34905131040,67645734912} s2
  let s4 ← chosenChild 10 5352997124 {4095,258048,1107038335,2181570690,5352997124,8726282760,17452565520,34905131040,67645734912} s3
  chosenChild 9 67679031423 {4095,258048,1107038335,2181570690,5352997124,8726282760,17452565520,34905131040,67679031423} s4

theorem checked_five_gate_branch :
    ∃ state, afterFive = some state ∧ ¬ feasibleBranch INP_ALL CELL_FULL TARGET_FULL [] 1 9 1 state := by
  have check : (afterFive.map (fun state => (state.ws.map W.tt).toFinset)) = some obstructionWires := by
    decide +kernel
  obtain ⟨state, atState⟩ : ∃ state, afterFive = some state := by
    cases eq : afterFive with
    | none => simp [eq] at check
    | some state => exact ⟨state,rfl⟩
  refine ⟨state, atState, ?_⟩
  simp only [atState, Option.map_some, Option.some.injEq] at check
  rintro ⟨_,zs,length,_,_,_,trace⟩
  have run := livePor_to_trace trace
  rw [check] at run
  exact impossible_signed_suffix length run

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.checked_five_gate_branch
