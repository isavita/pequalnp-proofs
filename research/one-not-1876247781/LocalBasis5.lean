import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def basis_f5 : List ℕ := [225280, 14417920, 922746880, 1090785280, 2181570560, 4363141120, 34905128960, 59055800320]
def prices_f5 : List (ℕ × ℕ) := [(323825664, 7), (53435633664, 7), (25082032128, 8), (852172800, 7), (55630049280, 9), (20719939584, 7), (57797726208, 8), (869216256, 8), (55616679936, 8), (20724920320, 8)]
private theorem lower_f5_0 : localRefute basis_f5 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_1 : localRefute basis_f5 53435633664 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_2 : localRefute basis_f5 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_3 : localRefute basis_f5 852172800 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_4 : localRefute basis_f5 55630049280 8 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_5 : localRefute basis_f5 20719939584 6 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_6 : localRefute basis_f5 57797726208 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_7 : localRefute basis_f5 869216256 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_8 : localRefute basis_f5 55616679936 7 1 := verifiedCut (by decide +kernel)
private theorem lower_f5_9 : localRefute basis_f5 20724920320 7 1 := verifiedCut (by decide +kernel)
theorem valid_f5 : ∀ p ∈ prices_f5, localRefute basis_f5 p.1 (p.2-1) 1 :=
  ball_cons lower_f5_0 (ball_cons lower_f5_1 (ball_cons lower_f5_2 (ball_cons lower_f5_3 (ball_cons lower_f5_4 (ball_cons lower_f5_5 (ball_cons lower_f5_6 (ball_cons lower_f5_7 (ball_cons lower_f5_8 (ball_cons lower_f5_9 (ball_nil))))))))))
def words_f5 := inputWords basis_f5 59993190400 1742028800 prices_f5
def states_f5 := initialStates words_f5 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28e18e28e3 10
def binary_f5 := states_f5.flatMap (kidsLB 59993190400 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def unary_f5 := states_f5.flatMap (kidsLU 59993190400 0x7ffffffffffffffffffffffff 0x820820820820820 9)
theorem config_f5 : checkInputs basis_f5 59993190400 1742028800 58251161600 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28e18e28e3 10 prices_f5 words_f5 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124687__k15
