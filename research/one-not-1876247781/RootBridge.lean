import RootLedger
import Upper15

namespace PEqualNP.Outside.V_meta_124687__k15

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalized_roots : fullRoots 14 = supportIDs.map initialWireSet := by
  unfold fullRoots
  rw [baseWords_correct, compareBits_correct]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initialized : checkInputs INP_ALL CELL_FULL TARGET_FULL
    (CELL_FULL ^^^ TARGET_FULL) fullComparisons 0 0 14 [] fullWords = true := by
  rw [baseWords_correct, compareBits_correct]
  decide +kernel

/-- Discharging the listed 14-gate obstructions suffices for the original
one-NOT minimum in the project's circuit model. -/
theorem exact_of_supports (refuted : ∀ mask ∈ supportIDs, RootImpossible 14 mask) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C →
      15 ≤ C.size) := by
  have lower := exclude_full_roots initialized (by
    intro s hs
    rw [normalized_roots] at hs
    obtain ⟨mask,hm,rfl⟩ := List.mem_map.mp hs
    exact refuted mask hm)
  exact ⟨Circuit1876247781.upper, fun c hf _ hn hr => lower_of_refute lower c hf hn hr⟩

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.exact_of_supports
