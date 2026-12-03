import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis1 : List ℕ := [22, 1408, 369098752, 33562754, 67125508]

private theorem cut1_0 : localRefute shapeBasis1 369190272 7 1 := verifiedCut (by decide +kernel)

private theorem cut1_1 : localRefute shapeBasis1 91542 6 1 := verifiedCut (by decide +kernel)

private theorem cut1_2 : localRefute shapeBasis1 302063616 3 1 := verifiedCut (by decide +kernel)

private theorem cut1_3 : localRefute shapeBasis1 369188886 5 1 := verifiedCut (by decide +kernel)

private theorem cut1_4 : localRefute shapeBasis1 335627540 5 1 := verifiedCut (by decide +kernel)

private theorem cut1_5 : localRefute shapeBasis1 302064786 5 1 := verifiedCut (by decide +kernel)

private theorem cut1_6 : localRefute shapeBasis1 91520 4 1 := verifiedCut (by decide +kernel)

private def cuts1 : List (ℕ × ℕ) := [(369190272, 8), (91542, 7), (302063616, 4), (369188886, 6), (335627540, 6), (302064786, 6), (91520, 5)]
theorem shapeBound1 : localRefute shapeBasis1 369190294 9 1 := by
  apply certifiedWithCuts (cuts := cuts1) (by decide +kernel)
  intro p hp
  simp only [cuts1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut1_0
  · exact cut1_1
  · exact cut1_2
  · exact cut1_3
  · exact cut1_4
  · exact cut1_5
  · exact cut1_6

end PEqualNP.Outside.V_meta_124687__k15
