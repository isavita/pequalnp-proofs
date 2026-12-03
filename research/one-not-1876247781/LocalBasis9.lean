import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f9 : List ℕ := [126976, 8126464, 17045440, 34087040, 68174080, 136348160, 520093696]
def prices_f9 : List (ℕ × ℕ) := [(419534400, 7), (391906752, 8), (494143296, 8), (460064448, 8), (323826880, 8), (486659904, 8), (453097152, 8), (460175040, 9), (528222144, 9), (426086400, 7)]
private theorem lower_f9_0 : localRefute basis_f9 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_1 : localRefute basis_f9 391906752 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_2 : localRefute basis_f9 494143296 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_3 : localRefute basis_f9 460064448 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_4 : localRefute basis_f9 323826880 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_5 : localRefute basis_f9 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_6 : localRefute basis_f9 453097152 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_7 : localRefute basis_f9 460175040 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_8 : localRefute basis_f9 528222144 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f9_9 : localRefute basis_f9 426086400 6 1 := verifiedCut (by decide +kernel)
theorem valid_f9 : ∀ p ∈ prices_f9, localRefute basis_f9 p.1 (p.2-1) 1 := by
  intro p hp; simp only [prices_f9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_f9_0
  · exact lower_f9_1
  · exact lower_f9_2
  · exact lower_f9_3
  · exact lower_f9_4
  · exact lower_f9_5
  · exact lower_f9_6
  · exact lower_f9_7
  · exact lower_f9_8
  · exact lower_f9_9
def words_f9 := inputWords basis_f9 528349120 257246400 prices_f9
def states_f9 := initialStates words_f9 0xffffffffffffffffffffffff 0x820820820820820 0x8e18628a28a28a3 10
def binary_f9 := states_f9.flatMap (kidsLB 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
def unary_f9 := states_f9.flatMap (kidsLU 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f9 : checkInputs basis_f9 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 0x8e18628a28a28a3 10 prices_f9 words_f9 = true := by decide +kernel
#eval (states_f9.length, binary_f9.length, unary_f9.length)
end PEqualNP.Outside.V_meta_124687__k15
