import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f13 : List ℕ := [55, 3520, 225280, 266305, 532610, 8521760, 14434564]
def prices_f13 : List (ℕ × ℕ) := [(5592405, 8), (13847860, 8), (14114165, 9), (14380470, 9), (203889, 7), (14646720, 8), (6125015, 8), (13581555, 9), (228855, 9), (14380416, 7)]
private theorem lower_f13_0 : localRefute basis_f13 5592405 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_1 : localRefute basis_f13 13847860 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_2 : localRefute basis_f13 14114165 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_3 : localRefute basis_f13 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_4 : localRefute basis_f13 203889 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_5 : localRefute basis_f13 14646720 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_6 : localRefute basis_f13 6125015 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_7 : localRefute basis_f13 13581555 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_8 : localRefute basis_f13 228855 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f13_9 : localRefute basis_f13 14380416 6 1 := verifiedCut (by decide +kernel)
theorem valid_f13 : ∀ p ∈ prices_f13, localRefute basis_f13 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f13_0
  · exact lower_f13_1
  · exact lower_f13_2
  · exact lower_f13_3
  · exact lower_f13_4
  · exact lower_f13_5
  · exact lower_f13_6
  · exact lower_f13_7
  · exact lower_f13_8
  · exact lower_f13_9
def words_f13 := inputWords basis_f13 14646775 13976805 prices_f13
def states_f13 := initialStates words_f13 0xffffffffffffffffffffffff 0x820820820820820 0x8e18628a38618a2 10
def binary_f13 := states_f13.flatMap (kidsLB 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
def unary_f13 := states_f13.flatMap (kidsLU 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f13 : checkInputs basis_f13 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 0x8e18628a38618a2 10 prices_f13 words_f13 = true := by decide +kernel
#eval (states_f13.length, binary_f13.length, unary_f13.length)
end PEqualNP.Outside.V_meta_124687__k15
