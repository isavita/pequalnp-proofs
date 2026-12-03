import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f18 : List ℕ := [54, 3456, 221184, 905969664, 2181046402, 4362092804, 58519062560]
def prices_f18 : List (ℕ × ℕ) := [(58888252800, 9), (54526156850, 7), (55834791220, 7), (839068800, 7), (58888031670, 8), (872631552, 7), (224694, 8), (906190902, 8), (58888249398, 8), (54525955250, 7)]
private theorem lower_f18_0 : localRefute basis_f18 58888252800 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_1 : localRefute basis_f18 54526156850 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_2 : localRefute basis_f18 55834791220 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_3 : localRefute basis_f18 839068800 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_4 : localRefute basis_f18 58888031670 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_5 : localRefute basis_f18 872631552 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_6 : localRefute basis_f18 224694 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_7 : localRefute basis_f18 906190902 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_8 : localRefute basis_f18 58888249398 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f18_9 : localRefute basis_f18 54525955250 6 1 := verifiedCut (by decide +kernel)
theorem valid_f18 : ∀ p ∈ prices_f18, localRefute basis_f18 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f18_0
  · exact lower_f18_1
  · exact lower_f18_2
  · exact lower_f18_3
  · exact lower_f18_4
  · exact lower_f18_5
  · exact lower_f18_6
  · exact lower_f18_7
  · exact lower_f18_8
  · exact lower_f18_9
def words_f18 := inputWords basis_f18 58888252854 637617316 prices_f18
def states_f18 := initialStates words_f18 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28e28e38e1 10
def binary_f18 := states_f18.flatMap (kidsLB 58888252854 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def unary_f18 := states_f18.flatMap (kidsLU 58888252854 0x7ffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f18 : checkInputs basis_f18 58888252854 637617316 58250635538 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28e28e38e1 10 prices_f18 words_f18 = true := by decide +kernel
#eval (states_f18.length, binary_f18.length, unary_f18.length)
end PEqualNP.Outside.V_meta_124687__k15
