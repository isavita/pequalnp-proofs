import AllRootCases
import AllFamilyCases
import Upper18

open MonotoneMatrix5577210073
open PEqualNP.Outside.V_meta_124220__k18_search.Target

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124220__k18 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  refine ⟨upper18,?_⟩
  intro C mono reads answer
  apply injectiveProducerLower18 ?_ C mono reads answer
  intro N D S K inj cap root
  let index := (K.matching,K.numbered.unbranchMask)
  have inside : index ∈ FastRoots.roots :=
    (congrArg (fun xs => index ∈ xs) FastRoots.roots_complete).mpr root
  have covered : ExactReduction.adequate index := ExactReduction.allRoot index inside
  obtain ⟨fam,listed,per⟩ := Producer.covered_by_adequate K cap covered
  have onRoster := (congrArg (fun fs => fam ∈ fs) SignalPrices.candidate_roster).mp listed
  have retained := SignalPrices.retained_of_realization K inj cap fam onRoster per
  have excluded : ExactReduction.impossible fam := ExactReduction.allFamily fam retained
  exact excluded K inj cap per

#print axioms PEqualNP.Outside.V_meta_124220__k18
