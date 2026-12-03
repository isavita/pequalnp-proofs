import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5d91cdb80377 : List ℕ := [94208, 6029312, 385875968, 4363141120, 17452564480, 19634135040, 24696061952]
def pricesExtra5d91cdb80377 : List (ℕ × ℕ) := [(25082032128, 8), (20724920320, 8), (302063616, 4), (5368729600, 4), (323747840, 5), (25087967232, 7), (391999488, 7), (24702185472, 7), (7635496960, 7), (24696156160, 6)]
private theorem sub5d91cdb80377_0 : localRefute wiresExtra5d91cdb80377 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_1 : localRefute wiresExtra5d91cdb80377 20724920320 7 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_2 : localRefute wiresExtra5d91cdb80377 302063616 3 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_3 : localRefute wiresExtra5d91cdb80377 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_4 : localRefute wiresExtra5d91cdb80377 323747840 4 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_5 : localRefute wiresExtra5d91cdb80377 25087967232 6 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_6 : localRefute wiresExtra5d91cdb80377 391999488 6 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_7 : localRefute wiresExtra5d91cdb80377 24702185472 6 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_8 : localRefute wiresExtra5d91cdb80377 7635496960 6 1 := verifiedCut (by decide +kernel)
private theorem sub5d91cdb80377_9 : localRefute wiresExtra5d91cdb80377 24696156160 5 1 := verifiedCut (by decide +kernel)
theorem validExtra5d91cdb80377 : ∀ p ∈ pricesExtra5d91cdb80377, localRefute wiresExtra5d91cdb80377 p.1 (p.2-1) 1 := ball_cons sub5d91cdb80377_0 (ball_cons sub5d91cdb80377_1 (ball_cons sub5d91cdb80377_2 (ball_cons sub5d91cdb80377_3 (ball_cons sub5d91cdb80377_4 (ball_cons sub5d91cdb80377_5 (ball_cons sub5d91cdb80377_6 (ball_cons sub5d91cdb80377_7 (ball_cons sub5d91cdb80377_8 (ball_cons sub5d91cdb80377_9 (ball_nil))))))))))
def wordsExtra5d91cdb80377 := inputWords wiresExtra5d91cdb80377 25088061440 1196769280 pricesExtra5d91cdb80377
def rootsExtra5d91cdb80377 := initialStates wordsExtra5d91cdb80377 0x7fffffffffffffff 0x820820820820820 0x8e28a28a4965861 9
theorem settingsExtra5d91cdb80377 : checkInputs wiresExtra5d91cdb80377 25088061440 1196769280 23891292160 0x7fffffffffffffff 0x820820820820820 0x8e28a28a4965861 9 pricesExtra5d91cdb80377 wordsExtra5d91cdb80377 = true := by decide +kernel
def child5d91cdb80377B := rootsExtra5d91cdb80377.flatMap (kidsLB 25088061440 0x7fffffffffffffff 0x820820820820820 8)
def child5d91cdb80377U := rootsExtra5d91cdb80377.flatMap (kidsLU 25088061440 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
