import ClosedSupports

namespace PEqualNP.Outside.V_meta_124687__k15

def supportIDs : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]

private def wordsOf (s : St) : Finset ℕ := (s.ws.map W.tt).toFinset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem support_ledger :
    (fullRoots 14).length = 49 ∧
    ((fullRoots 14).map wordsOf).toFinset = (supportIDs.map (fun i => wordsOf (initialWireSet i))).toFinset ∧
    (supportIDs.filter (fun i => !(excludedByRestriction.contains i))).length = 23 ∧
    ∀ mask ∈ excludedByRestriction, RootImpossible 14 mask := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, twenty_six_supports.2.2⟩

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.support_ledger
