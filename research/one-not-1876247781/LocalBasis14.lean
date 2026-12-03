import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f14 : List ℕ := [3776, 241664, 17043520, 34087040, 136348160, 552470528, 989855744]
def prices_f14 : List (ℕ × ℕ) := [(852172800, 7), (954207744, 7), (954433536, 7), (835132480, 8), (988524160, 9), (971480640, 9), (852176000, 8), (954437120, 8), (988286592, 8), (988520448, 8)]
private theorem lower_f14_0 : localRefute basis_f14 852172800 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_1 : localRefute basis_f14 954207744 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_2 : localRefute basis_f14 954433536 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_3 : localRefute basis_f14 835132480 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_4 : localRefute basis_f14 988524160 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_5 : localRefute basis_f14 971480640 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_6 : localRefute basis_f14 852176000 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_7 : localRefute basis_f14 954437120 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_8 : localRefute basis_f14 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f14_9 : localRefute basis_f14 988520448 7 1 := verifiedCut (by decide +kernel)
theorem valid_f14 : ∀ p ∈ prices_f14, localRefute basis_f14 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f14_0
  · exact lower_f14_1
  · exact lower_f14_2
  · exact lower_f14_3
  · exact lower_f14_4
  · exact lower_f14_5
  · exact lower_f14_6
  · exact lower_f14_7
  · exact lower_f14_8
  · exact lower_f14_9
def words_f14 := inputWords basis_f14 1005567680 734332096 prices_f14
def states_f14 := initialStates words_f14 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a38e3 10
def binary_f14 := states_f14.flatMap (kidsLB 1005567680 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def unary_f14 := states_f14.flatMap (kidsLU 1005567680 0x7ffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f14 : checkInputs basis_f14 1005567680 734332096 271235584 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a38e3 10 prices_f14 words_f14 = true := by decide +kernel
#eval (states_f14.length, binary_f14.length, unary_f14.length)
end PEqualNP.Outside.V_meta_124687__k15
