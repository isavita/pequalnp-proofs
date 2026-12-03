import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f8 : List ℕ := [3776, 241664, 16781377, 33562754, 134251067, 537004064, 989855744]
def prices_f8 : List (ℕ × ℕ) := [(419532825, 7), (939527736, 7), (939753528, 7), (453097179, 9), (956305017, 8), (453095451, 8), (956534841, 8), (973316154, 8), (973082298, 8), (419534425, 8)]
private theorem lower_f8_0 : localRefute basis_f8 419532825 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_1 : localRefute basis_f8 939527736 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_2 : localRefute basis_f8 939753528 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_3 : localRefute basis_f8 453097179 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_4 : localRefute basis_f8 956305017 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_5 : localRefute basis_f8 453095451 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_6 : localRefute basis_f8 956534841 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_7 : localRefute basis_f8 973316154 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_8 : localRefute basis_f8 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f8_9 : localRefute basis_f8 419534425 7 1 := verifiedCut (by decide +kernel)
theorem valid_f8 : ∀ p ∈ prices_f8, localRefute basis_f8 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f8_0
  · exact lower_f8_1
  · exact lower_f8_2
  · exact lower_f8_3
  · exact lower_f8_4
  · exact lower_f8_5
  · exact lower_f8_6
  · exact lower_f8_7
  · exact lower_f8_8
  · exact lower_f8_9
def words_f8 := inputWords basis_f8 990101243 721487073 prices_f8
def states_f8 := initialStates words_f8 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28638e3 10
def binary_f8 := states_f8.flatMap (kidsLB 990101243 0xfffffffffffffffffffffffff 0x820820820820820 9)
def unary_f8 := states_f8.flatMap (kidsLU 990101243 0xfffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f8 : checkInputs basis_f8 990101243 721487073 268614170 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28638e3 10 prices_f8 words_f8 = true := by decide +kernel
#eval (states_f8.length, binary_f8.length, unary_f8.length)
end PEqualNP.Outside.V_meta_124687__k15
