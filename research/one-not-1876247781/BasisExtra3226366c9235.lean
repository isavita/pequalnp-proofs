import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3226366c9235 : List ℕ := [23, 94208, 6029312, 17043521, 272696336, 386408578]
def pricesExtra3226366c9235 : List (ℕ × ℕ) := [(369100182, 7), (117469639, 8), (1864128, 8), (91542, 8), (5768598, 8), (119304640, 8), (385877463, 8), (369190294, 8), (374867350, 8), (29127, 8)]
private theorem sub3226366c9235_0 : localRefute wiresExtra3226366c9235 369100182 6 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_1 : localRefute wiresExtra3226366c9235 117469639 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_2 : localRefute wiresExtra3226366c9235 1864128 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_3 : localRefute wiresExtra3226366c9235 91542 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_4 : localRefute wiresExtra3226366c9235 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_5 : localRefute wiresExtra3226366c9235 119304640 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_6 : localRefute wiresExtra3226366c9235 385877463 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_7 : localRefute wiresExtra3226366c9235 369190294 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_8 : localRefute wiresExtra3226366c9235 374867350 7 1 := verifiedCut (by decide +kernel)
private theorem sub3226366c9235_9 : localRefute wiresExtra3226366c9235 29127 7 1 := verifiedCut (by decide +kernel)
theorem validExtra3226366c9235 : ∀ p ∈ pricesExtra3226366c9235, localRefute wiresExtra3226366c9235 p.1 (p.2-1) 1 := ball_cons sub3226366c9235_0 (ball_cons sub3226366c9235_1 (ball_cons sub3226366c9235_2 (ball_cons sub3226366c9235_3 (ball_cons sub3226366c9235_4 (ball_cons sub3226366c9235_5 (ball_cons sub3226366c9235_6 (ball_cons sub3226366c9235_7 (ball_cons sub3226366c9235_8 (ball_cons sub3226366c9235_9 (ball_nil))))))))))
def wordsExtra3226366c9235 := inputWords wiresExtra3226366c9235 392000983 123028677 pricesExtra3226366c9235
def rootsExtra3226366c9235 := initialStates wordsExtra3226366c9235 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10
theorem settingsExtra3226366c9235 : checkInputs wiresExtra3226366c9235 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10 pricesExtra3226366c9235 wordsExtra3226366c9235 = true := by decide +kernel
def child3226366c9235B := rootsExtra3226366c9235.flatMap (kidsLB 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
def child3226366c9235U := rootsExtra3226366c9235.flatMap (kidsLU 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
