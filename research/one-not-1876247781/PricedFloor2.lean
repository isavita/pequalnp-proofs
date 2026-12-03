import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis2 : List ℕ := [1472, 94208, 385875968, 2181046400, 4362092800, 17448371200]

private theorem cut2_0 : localRefute shapeBasis2 22900987200 8 1 := verifiedCut (by decide +kernel)

private theorem cut2_1 : localRefute shapeBasis2 25082032128 8 1 := verifiedCut (by decide +kernel)

private theorem cut2_2 : localRefute shapeBasis2 24696157632 8 1 := verifiedCut (by decide +kernel)

private theorem cut2_3 : localRefute shapeBasis2 25081939392 7 1 := verifiedCut (by decide +kernel)

private theorem cut2_4 : localRefute shapeBasis2 22548665664 6 1 := verifiedCut (by decide +kernel)

private theorem cut2_5 : localRefute shapeBasis2 22900985856 6 1 := verifiedCut (by decide +kernel)

private theorem cut2_6 : localRefute shapeBasis2 5368729600 3 1 := verifiedCut (by decide +kernel)

private def cuts2 : List (ℕ × ℕ) := [(22900987200, 9), (25082032128, 9), (24696157632, 9), (25081939392, 8), (22548665664, 7), (22900985856, 7), (5368729600, 4)]
theorem shapeBound2 : localRefute shapeBasis2 25082033600 10 1 := by
  apply certifiedWithCuts (cuts := cuts2) (by decide +kernel)
  intro p hp
  simp only [cuts2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut2_0
  · exact cut2_1
  · exact cut2_2
  · exact cut2_3
  · exact cut2_4
  · exact cut2_5
  · exact cut2_6

end PEqualNP.Outside.V_meta_124687__k15
