import ShapeCases0
import PricedCases1
import PricedCases2
import PricedCases3
import FinalCases4
import FinalCases5
import FinalCases6
import FinalCases7
import FinalCases8

namespace PEqualNP.Outside.V_meta_124687__k15

def excludedByRestriction : List ℕ := [2031, 2039, 2043, 3039, 3055, 3063, 3067, 3069, 3070, 3567, 3579, 3581, 3582, 3823, 3831, 3835, 3838, 3935, 3951, 3965, 3966, 3999, 4015, 4027, 4029, 4030]

theorem twenty_six_supports : excludedByRestriction.length = 26 ∧ excludedByRestriction.Nodup ∧
    ∀ mask ∈ excludedByRestriction, RootImpossible 14 mask := by
  refine ⟨by decide, by decide, ?_⟩
  intro mask member
  simp only [excludedByRestriction, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root2031
  · exact root2039
  · exact root2043
  · exact root3039
  · exact root3055
  · exact root3063
  · exact root3067
  · exact root3069
  · exact root3070
  · exact root3567
  · exact root3579
  · exact root3581
  · exact root3582
  · exact root3823
  · exact root3831
  · exact root3835
  · exact root3838
  · exact root3935
  · exact root3951
  · exact root3965
  · exact root3966
  · exact root3999
  · exact root4015
  · exact root4027
  · exact root4029
  · exact root4030

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.twenty_six_supports
