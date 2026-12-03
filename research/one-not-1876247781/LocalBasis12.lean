import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f12 : List ℕ := [3776, 241664, 32247872, 34087040, 136348160, 545392640, 989855744]
def prices_f12 : List (ℕ × ℕ) := [(323825664, 7), (426086400, 7), (869010624, 8), (460064448, 8), (971247168, 8), (835132480, 8), (460173312, 8), (869216256, 8), (971476992, 8), (323826880, 8)]
private theorem lower_f12_0 : localRefute basis_f12 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_1 : localRefute basis_f12 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_2 : localRefute basis_f12 869010624 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_3 : localRefute basis_f12 460064448 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_4 : localRefute basis_f12 971247168 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_5 : localRefute basis_f12 835132480 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_6 : localRefute basis_f12 460173312 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_7 : localRefute basis_f12 869216256 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_8 : localRefute basis_f12 971476992 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f12_9 : localRefute basis_f12 323826880 7 1 := verifiedCut (by decide +kernel)
theorem valid_f12 : ∀ p ∈ prices_f12, localRefute basis_f12 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f12_0
  · exact lower_f12_1
  · exact lower_f12_2
  · exact lower_f12_3
  · exact lower_f12_4
  · exact lower_f12_5
  · exact lower_f12_6
  · exact lower_f12_7
  · exact lower_f12_8
  · exact lower_f12_9
def words_f12 := inputWords basis_f12 1005567680 734332096 prices_f12
def states_f12 := initialStates words_f12 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28e3 10
def binary_f12 := states_f12.flatMap (kidsLB 1005567680 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def unary_f12 := states_f12.flatMap (kidsLU 1005567680 0x7ffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f12 : checkInputs basis_f12 1005567680 734332096 271235584 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28e3 10 prices_f12 words_f12 = true := by decide +kernel
#eval (states_f12.length, binary_f12.length, unary_f12.length)
end PEqualNP.Outside.V_meta_124687__k15
