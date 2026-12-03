import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f16 : List ℕ := [1984, 126976, 520093696, 1090523200, 2181046400, 8724185600, 33353122048]
def prices_f16 : List (ℕ × ℕ) := [(25082032128, 8), (31625170944, 8), (23991510400, 8), (22900987200, 8), (33806217216, 9), (31625172800, 9), (25082033600, 9), (32715696000, 9), (33286125504, 8), (419534400, 7)]
private theorem lower_f16_0 : localRefute basis_f16 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_1 : localRefute basis_f16 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_2 : localRefute basis_f16 23991510400 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_3 : localRefute basis_f16 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_4 : localRefute basis_f16 33806217216 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_5 : localRefute basis_f16 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_6 : localRefute basis_f16 25082033600 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_7 : localRefute basis_f16 32715696000 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_8 : localRefute basis_f16 33286125504 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f16_9 : localRefute basis_f16 419534400 6 1 := verifiedCut (by decide +kernel)
theorem valid_f16 : ∀ p ∈ prices_f16, localRefute basis_f16 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f16_0
  · exact lower_f16_1
  · exact lower_f16_2
  · exact lower_f16_3
  · exact lower_f16_4
  · exact lower_f16_5
  · exact lower_f16_6
  · exact lower_f16_7
  · exact lower_f16_8
  · exact lower_f16_9
def words_f16 := inputWords basis_f16 33806219200 1325483200 prices_f16
def states_f16 := initialStates words_f16 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28618618a28a2 10
def binary_f16 := states_f16.flatMap (kidsLB 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
def unary_f16 := states_f16.flatMap (kidsLU 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f16 : checkInputs basis_f16 33806219200 1325483200 32480736000 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28618618a28a2 10 prices_f16 words_f16 = true := by decide +kernel
#eval (states_f16.length, binary_f16.length, unary_f16.length)
end PEqualNP.Outside.V_meta_124687__k15
