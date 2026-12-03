import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f10 : List ℕ := [55, 225280, 266305, 536002, 1065220, 8521760, 14417920]
def prices_f10 : List (ℕ × ℕ) := [(212211, 8), (95703, 8), (224694, 8), (13315250, 8), (5059795, 8), (13581555, 9), (6125015, 9), (228855, 9), (14380470, 9), (5768598, 6)]
private theorem lower_f10_0 : localRefute basis_f10 212211 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_1 : localRefute basis_f10 95703 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_2 : localRefute basis_f10 224694 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_3 : localRefute basis_f10 13315250 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_4 : localRefute basis_f10 5059795 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_5 : localRefute basis_f10 13581555 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_6 : localRefute basis_f10 6125015 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_7 : localRefute basis_f10 228855 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_8 : localRefute basis_f10 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f10_9 : localRefute basis_f10 5768598 5 1 := verifiedCut (by decide +kernel)
theorem valid_f10 : ∀ p ∈ prices_f10, localRefute basis_f10 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f10_0
  · exact lower_f10_1
  · exact lower_f10_2
  · exact lower_f10_3
  · exact lower_f10_4
  · exact lower_f10_5
  · exact lower_f10_6
  · exact lower_f10_7
  · exact lower_f10_8
  · exact lower_f10_9
def words_f10 := inputWords basis_f10 14646775 13976805 prices_f10
def states_f10 := initialStates words_f10 0xffffffffffffffffffffffff 0x820820820820820 0x9218618628a28a2 10
def binary_f10 := states_f10.flatMap (kidsLB 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
def unary_f10 := states_f10.flatMap (kidsLU 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f10 : checkInputs basis_f10 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 0x9218618628a28a2 10 prices_f10 words_f10 = true := by decide +kernel
#eval (states_f10.length, binary_f10.length, unary_f10.length)
end PEqualNP.Outside.V_meta_124687__k15
