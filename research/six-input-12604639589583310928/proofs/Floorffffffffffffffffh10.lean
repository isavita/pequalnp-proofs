import InversionLower
import Floorffffffffff33ff33h10

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffffffffffffff_10 : LowU true 0xffffffffffffffff target 10 :=
  prove_lowU true false 0xffffffffffffffff target 0x51135313550fafaf [4, 6, 12, 14, 20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 37, 38, 39, 42, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xffffffffff33ff33] [10] 9
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffffffffff33ff33_10⟩, True.intro⟩ (by decide +kernel)

theorem at_least_12 (budget : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) budget) : 12 ≤ budget := by
  obtain ⟨C, legal, size, computes⟩ := hs
  have negs := two_negations legal computes
  have bins := lowU_to_circ_lb f_ffffffffffffffff_10 (by decide) C legal (fun h => by cases h) computes
  have part := countP_split C.gates
  change C.gates.length ≤ budget at size
  omega

#print axioms at_least_12

end SixInput128114
