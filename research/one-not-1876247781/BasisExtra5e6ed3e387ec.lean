import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5e6ed3e387ec : List ℕ := [55, 14417920, 922746880, 1090785281, 4363141124, 17452564496, 34905128992, 59055800320]
def pricesExtra5e6ed3e387ec : List (ℕ × ℕ) := [(318844947, 7), (852172850, 8), (20724920320, 8), (25082032151, 9), (55616679987, 9), (391999511, 9), (24702185495, 9), (54774411315, 9), (58888249398, 9), (59056025655, 9)]
private theorem sub5e6ed3e387ec_0 : localRefute wiresExtra5e6ed3e387ec 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_1 : localRefute wiresExtra5e6ed3e387ec 852172850 7 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_2 : localRefute wiresExtra5e6ed3e387ec 20724920320 7 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_3 : localRefute wiresExtra5e6ed3e387ec 25082032151 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_4 : localRefute wiresExtra5e6ed3e387ec 55616679987 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_5 : localRefute wiresExtra5e6ed3e387ec 391999511 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_6 : localRefute wiresExtra5e6ed3e387ec 24702185495 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_7 : localRefute wiresExtra5e6ed3e387ec 54774411315 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_8 : localRefute wiresExtra5e6ed3e387ec 58888249398 8 1 := verifiedCut (by decide +kernel)
private theorem sub5e6ed3e387ec_9 : localRefute wiresExtra5e6ed3e387ec 59056025655 8 1 := verifiedCut (by decide +kernel)
theorem validExtra5e6ed3e387ec : ∀ p ∈ pricesExtra5e6ed3e387ec, localRefute wiresExtra5e6ed3e387ec p.1 (p.2-1) 1 := ball_cons sub5e6ed3e387ec_0 (ball_cons sub5e6ed3e387ec_1 (ball_cons sub5e6ed3e387ec_2 (ball_cons sub5e6ed3e387ec_3 (ball_cons sub5e6ed3e387ec_4 (ball_cons sub5e6ed3e387ec_5 (ball_cons sub5e6ed3e387ec_6 (ball_cons sub5e6ed3e387ec_7 (ball_cons sub5e6ed3e387ec_8 (ball_cons sub5e6ed3e387ec_9 (ball_nil))))))))))
def wordsExtra5e6ed3e387ec := inputWords wiresExtra5e6ed3e387ec 59993190455 1742028837 pricesExtra5e6ed3e387ec
def rootsExtra5e6ed3e387ec := initialStates wordsExtra5e6ed3e387ec 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e4 11
theorem settingsExtra5e6ed3e387ec : checkInputs wiresExtra5e6ed3e387ec 59993190455 1742028837 58251161618 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e4 11 pricesExtra5e6ed3e387ec wordsExtra5e6ed3e387ec = true := by decide +kernel
def child5e6ed3e387ecB := rootsExtra5e6ed3e387ec.flatMap (kidsLB 59993190455 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def child5e6ed3e387ecU := rootsExtra5e6ed3e387ec.flatMap (kidsLU 59993190455 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
end PEqualNP.Outside.V_meta_124687__k15
