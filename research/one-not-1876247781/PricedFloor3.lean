import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis3 : List ℕ := [29, 486539264, 31138512896, 4362092548, 8724185096, 17448370192]

private theorem cut3_0 : localRefute shapeBasis3 22548664341 7 1 := verifiedCut (by decide +kernel)

private theorem cut3_1 : localRefute shapeBasis3 22900985856 7 1 := verifiedCut (by decide +kernel)

private theorem cut3_2 : localRefute shapeBasis3 31138631709 8 1 := verifiedCut (by decide +kernel)

private theorem cut3_3 : localRefute shapeBasis3 31625170944 8 1 := verifiedCut (by decide +kernel)

private theorem cut3_4 : localRefute shapeBasis3 22900985877 8 1 := verifiedCut (by decide +kernel)

private theorem cut3_5 : localRefute shapeBasis3 419532825 6 1 := verifiedCut (by decide +kernel)

private theorem cut3_6 : localRefute shapeBasis3 27263078400 6 1 := verifiedCut (by decide +kernel)

private def cuts3 : List (ℕ × ℕ) := [(22548664341, 8), (22900985856, 8), (31138631709, 9), (31625170944, 9), (22900985877, 9), (419532825, 7), (27263078400, 7)]
theorem shapeBound3 : localRefute shapeBasis3 31625170973 10 1 := by
  apply certifiedWithCuts (cuts := cuts3) (by decide +kernel)
  intro p hp
  simp only [cuts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut3_0
  · exact cut3_1
  · exact cut3_2
  · exact cut3_3
  · exact cut3_4
  · exact cut3_5
  · exact cut3_6

end PEqualNP.Outside.V_meta_124687__k15
