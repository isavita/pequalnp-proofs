import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f11 : List ℕ := [3520, 14417920, 17043520, 34087040, 68382976, 545392640, 922746880]
def prices_f11 : List (ℕ × ℕ) := [(872631552, 7), (920346624, 8), (391999488, 8), (889412928, 8), (906194304, 8), (886263040, 8), (920350080, 9), (14646720, 8), (855850176, 8), (869216256, 8)]
private theorem lower_f11_0 : localRefute basis_f11 872631552 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_1 : localRefute basis_f11 920346624 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_2 : localRefute basis_f11 391999488 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_3 : localRefute basis_f11 889412928 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_4 : localRefute basis_f11 906194304 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_5 : localRefute basis_f11 886263040 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_6 : localRefute basis_f11 920350080 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_7 : localRefute basis_f11 14646720 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_8 : localRefute basis_f11 855850176 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f11_9 : localRefute basis_f11 869216256 7 1 := verifiedCut (by decide +kernel)
theorem valid_f11 : ∀ p ∈ prices_f11, localRefute basis_f11 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f11_0
  · exact lower_f11_1
  · exact lower_f11_2
  · exact lower_f11_3
  · exact lower_f11_4
  · exact lower_f11_5
  · exact lower_f11_6
  · exact lower_f11_7
  · exact lower_f11_8
  · exact lower_f11_9
def words_f11 := inputWords basis_f11 937393600 668288192 prices_f11
def states_f11 := initialStates words_f11 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a18a28a28a3 10
def binary_f11 := states_f11.flatMap (kidsLB 937393600 0x7ffffffffffffffffffffff 0x820820820820820 9)
def unary_f11 := states_f11.flatMap (kidsLU 937393600 0x7ffffffffffffffffffffff 0x820820820820820 9)
theorem config_f11 : checkInputs basis_f11 937393600 668288192 269105408 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a18a28a28a3 10 prices_f11 words_f11 = true := by decide +kernel
#eval (states_f11.length, binary_f11.length, unary_f11.length)
end PEqualNP.Outside.V_meta_124687__k15
