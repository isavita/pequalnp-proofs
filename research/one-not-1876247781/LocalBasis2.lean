import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f2 : List ℕ := [59, 3776, 241664, 15466496, 17043521, 34087042, 136348168, 545392672, 989855744]
def prices_f2 : List (ℕ × ℕ) := [(203889, 7), (318844947, 7), (419534400, 7), (443025024, 7), (839068800, 7), (939527736, 7), (954433536, 7), (323825664, 7), (419532825, 7), (426086400, 7)]
private theorem lower_f2_0 : localRefute basis_f2 203889 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_1 : localRefute basis_f2 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_2 : localRefute basis_f2 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_3 : localRefute basis_f2 443025024 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_4 : localRefute basis_f2 839068800 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_5 : localRefute basis_f2 939527736 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_6 : localRefute basis_f2 954433536 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_7 : localRefute basis_f2 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_8 : localRefute basis_f2 419532825 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f2_9 : localRefute basis_f2 426086400 6 1 := verifiedCut (by decide +kernel)
theorem valid_f2 : ∀ p ∈ prices_f2, localRefute basis_f2 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f2_0
  · exact lower_f2_1
  · exact lower_f2_2
  · exact lower_f2_3
  · exact lower_f2_4
  · exact lower_f2_5
  · exact lower_f2_6
  · exact lower_f2_7
  · exact lower_f2_8
  · exact lower_f2_9
def words_f2 := inputWords basis_f2 1005567739 734332129 prices_f2
def states_f2 := initialStates words_f2 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x924924924924924 11
def binary_f2 := states_f2.flatMap (kidsLB 1005567739 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def unary_f2 := states_f2.flatMap (kidsLU 1005567739 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
theorem config_f2 : checkInputs basis_f2 1005567739 734332129 271235610 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x924924924924924 11 prices_f2 words_f2 = true := by decide +kernel
#eval (states_f2.length, binary_f2.length, unary_f2.length)
end PEqualNP.Outside.V_meta_124687__k15
