import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f17 : List ℕ := [1984, 126976, 520093696, 1090523200, 2181046400, 4362092800, 33420247552]
def prices_f17 : List (ℕ × ℕ) := [(27263078400, 7), (31625172800, 9), (29444126400, 9), (29444124672, 8), (31625170944, 8), (32715696000, 9), (27263080000, 8), (436315776, 7), (33286125504, 8), (469878528, 7)]
private theorem lower_f17_0 : localRefute basis_f17 27263078400 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_1 : localRefute basis_f17 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_2 : localRefute basis_f17 29444126400 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_3 : localRefute basis_f17 29444124672 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_4 : localRefute basis_f17 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_5 : localRefute basis_f17 32715696000 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_6 : localRefute basis_f17 27263080000 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_7 : localRefute basis_f17 436315776 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_8 : localRefute basis_f17 33286125504 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f17_9 : localRefute basis_f17 469878528 6 1 := verifiedCut (by decide +kernel)
theorem valid_f17 : ∀ p ∈ prices_f17, localRefute basis_f17 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f17_0
  · exact lower_f17_1
  · exact lower_f17_2
  · exact lower_f17_3
  · exact lower_f17_4
  · exact lower_f17_5
  · exact lower_f17_6
  · exact lower_f17_7
  · exact lower_f17_8
  · exact lower_f17_9
def words_f17 := inputWords basis_f17 33806219200 1325483200 prices_f17
def states_f17 := initialStates words_f17 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28e28628a1863 10
def binary_f17 := states_f17.flatMap (kidsLB 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
def unary_f17 := states_f17.flatMap (kidsLU 33806219200 0xfffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f17 : checkInputs basis_f17 33806219200 1325483200 32480736000 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28e28628a1863 10 prices_f17 words_f17 = true := by decide +kernel
#eval (states_f17.length, binary_f17.length, unary_f17.length)
end PEqualNP.Outside.V_meta_124687__k15
