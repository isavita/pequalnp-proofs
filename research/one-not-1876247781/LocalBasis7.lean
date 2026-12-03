import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f7 : List ℕ := [3776, 241664, 16781377, 33562811, 134251016, 537004064, 989855744]
def prices_f7 : List (ℕ × ℕ) := [(318844947, 7), (973082298, 8), (839065650, 7), (212211, 8), (453097179, 9), (839068850, 8), (318846163, 8), (855850227, 9), (453095451, 8), (855846963, 8)]
private theorem lower_f7_0 : localRefute basis_f7 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_1 : localRefute basis_f7 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_2 : localRefute basis_f7 839065650 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_3 : localRefute basis_f7 212211 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_4 : localRefute basis_f7 453097179 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_5 : localRefute basis_f7 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_6 : localRefute basis_f7 318846163 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_7 : localRefute basis_f7 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_8 : localRefute basis_f7 453095451 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f7_9 : localRefute basis_f7 855846963 7 1 := verifiedCut (by decide +kernel)
theorem valid_f7 : ∀ p ∈ prices_f7, localRefute basis_f7 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f7_0
  · exact lower_f7_1
  · exact lower_f7_2
  · exact lower_f7_3
  · exact lower_f7_4
  · exact lower_f7_5
  · exact lower_f7_6
  · exact lower_f7_7
  · exact lower_f7_8
  · exact lower_f7_9
def words_f7 := inputWords basis_f7 990101243 721487073 prices_f7
def states_f7 := initialStates words_f7 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28628a18a38a3 10
def binary_f7 := states_f7.flatMap (kidsLB 990101243 0xfffffffffffffffffffffffff 0x820820820820820 9)
def unary_f7 := states_f7.flatMap (kidsLU 990101243 0xfffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f7 : checkInputs basis_f7 990101243 721487073 268614170 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28628a18a38a3 10 prices_f7 words_f7 = true := by decide +kernel
#eval (states_f7.length, binary_f7.length, unary_f7.length)
end PEqualNP.Outside.V_meta_124687__k15
