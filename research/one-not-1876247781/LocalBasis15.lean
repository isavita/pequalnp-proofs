import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f15 : List ℕ := [1984, 126976, 520093696, 1090523200, 4362092800, 8724185600, 33319559296]
def prices_f15 : List (ℕ × ℕ) := [(20719939584, 7), (23991510400, 8), (29444126400, 9), (20719940800, 8), (29444124672, 8), (25082032128, 8), (25082033600, 9), (32715696000, 9), (33286125504, 8), (419534400, 7)]
private theorem lower_f15_0 : localRefute basis_f15 20719939584 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_1 : localRefute basis_f15 23991510400 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_2 : localRefute basis_f15 29444126400 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_3 : localRefute basis_f15 20719940800 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_4 : localRefute basis_f15 29444124672 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_5 : localRefute basis_f15 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_6 : localRefute basis_f15 25082033600 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_7 : localRefute basis_f15 32715696000 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_8 : localRefute basis_f15 33286125504 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f15_9 : localRefute basis_f15 419534400 6 1 := verifiedCut (by decide +kernel)
theorem valid_f15 : ∀ p ∈ prices_f15, localRefute basis_f15 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f15_0
  · exact lower_f15_1
  · exact lower_f15_2
  · exact lower_f15_3
  · exact lower_f15_4
  · exact lower_f15_5
  · exact lower_f15_6
  · exact lower_f15_7
  · exact lower_f15_8
  · exact lower_f15_9
def words_f15 := inputWords basis_f15 33806219200 1325483200 prices_f15
def states_f15 := initialStates words_f15 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28618a28a18a3 10
def binary_f15 := states_f15.flatMap (kidsLB 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
def unary_f15 := states_f15.flatMap (kidsLU 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f15 : checkInputs basis_f15 33806219200 1325483200 32480736000 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28618a28a18a3 10 prices_f15 words_f15 = true := by decide +kernel
#eval (states_f15.length, binary_f15.length, unary_f15.length)
end PEqualNP.Outside.V_meta_124687__k15
