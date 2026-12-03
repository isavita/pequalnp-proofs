import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7ebf5264d9e0 : List ℕ := [23, 6029312, 17043521, 34087042, 272725008, 385875968]
def pricesExtra7ebf5264d9e0 : List (ℕ × ℕ) := [(91542, 7), (6124992, 8), (29127, 8), (5768598, 8), (369100182, 8), (95703, 8), (5858710, 8), (369190294, 8), (1864128, 8), (391906775, 9)]
private theorem sub7ebf5264d9e0_0 : localRefute wiresExtra7ebf5264d9e0 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_1 : localRefute wiresExtra7ebf5264d9e0 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_2 : localRefute wiresExtra7ebf5264d9e0 29127 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_3 : localRefute wiresExtra7ebf5264d9e0 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_4 : localRefute wiresExtra7ebf5264d9e0 369100182 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_5 : localRefute wiresExtra7ebf5264d9e0 95703 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_6 : localRefute wiresExtra7ebf5264d9e0 5858710 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_7 : localRefute wiresExtra7ebf5264d9e0 369190294 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_8 : localRefute wiresExtra7ebf5264d9e0 1864128 7 1 := verifiedCut (by decide +kernel)
private theorem sub7ebf5264d9e0_9 : localRefute wiresExtra7ebf5264d9e0 391906775 8 1 := verifiedCut (by decide +kernel)
theorem validExtra7ebf5264d9e0 : ∀ p ∈ pricesExtra7ebf5264d9e0, localRefute wiresExtra7ebf5264d9e0 p.1 (p.2-1) 1 := ball_cons sub7ebf5264d9e0_0 (ball_cons sub7ebf5264d9e0_1 (ball_cons sub7ebf5264d9e0_2 (ball_cons sub7ebf5264d9e0_3 (ball_cons sub7ebf5264d9e0_4 (ball_cons sub7ebf5264d9e0_5 (ball_cons sub7ebf5264d9e0_6 (ball_cons sub7ebf5264d9e0_7 (ball_cons sub7ebf5264d9e0_8 (ball_cons sub7ebf5264d9e0_9 (ball_nil))))))))))
def wordsExtra7ebf5264d9e0 := inputWords wiresExtra7ebf5264d9e0 392000983 123028677 pricesExtra7ebf5264d9e0
def rootsExtra7ebf5264d9e0 := initialStates wordsExtra7ebf5264d9e0 0x7ffffffffffffffffffffff 0x820820820820820 0x8628a28a28a28a3 10
theorem settingsExtra7ebf5264d9e0 : checkInputs wiresExtra7ebf5264d9e0 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 0x8628a28a28a28a3 10 pricesExtra7ebf5264d9e0 wordsExtra7ebf5264d9e0 = true := by decide +kernel
def child7ebf5264d9e0B := rootsExtra7ebf5264d9e0.flatMap (kidsLB 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
def child7ebf5264d9e0U := rootsExtra7ebf5264d9e0.flatMap (kidsLU 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
