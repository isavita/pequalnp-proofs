import ElevenBranch73

namespace SixInput128114
open SynthesisBounds TableRestriction

theorem at_least_13 (budget : Nat)
    (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) budget) : 13 ≤ budget := by
  obtain ⟨C,legal,size,computes⟩ := hs
  have negs := two_negations legal computes
  have bins := lowU_to_circ_lb RootEleven.result (by decide) C legal (fun h => by cases h) computes
  have count := countP_split C.gates
  change C.gates.length ≤ budget at size
  omega

#print axioms at_least_13

end SixInput128114
