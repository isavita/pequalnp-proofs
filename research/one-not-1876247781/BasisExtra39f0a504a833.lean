import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra39f0a504a833 : List ℕ := [23, 94208, 1459621953, 2181046402, 4362092804, 17448371216, 24696061952]
def pricesExtra39f0a504a833 : List (ℕ × ℕ) := [(117469639, 7), (318846163, 7), (91542, 7), (25081939415, 8), (25082033600, 8), (369100182, 7), (7516221895, 8), (385971671, 8), (20719940800, 7), (385877463, 7)]
private theorem sub39f0a504a833_0 : localRefute wiresExtra39f0a504a833 117469639 6 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_1 : localRefute wiresExtra39f0a504a833 318846163 6 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_2 : localRefute wiresExtra39f0a504a833 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_3 : localRefute wiresExtra39f0a504a833 25081939415 7 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_4 : localRefute wiresExtra39f0a504a833 25082033600 7 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_5 : localRefute wiresExtra39f0a504a833 369100182 6 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_6 : localRefute wiresExtra39f0a504a833 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_7 : localRefute wiresExtra39f0a504a833 385971671 7 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_8 : localRefute wiresExtra39f0a504a833 20719940800 6 1 := verifiedCut (by decide +kernel)
private theorem sub39f0a504a833_9 : localRefute wiresExtra39f0a504a833 385877463 6 1 := verifiedCut (by decide +kernel)
theorem validExtra39f0a504a833 : ∀ p ∈ pricesExtra39f0a504a833, localRefute wiresExtra39f0a504a833 p.1 (p.2-1) 1 := ball_cons sub39f0a504a833_0 (ball_cons sub39f0a504a833_1 (ball_cons sub39f0a504a833_2 (ball_cons sub39f0a504a833_3 (ball_cons sub39f0a504a833_4 (ball_cons sub39f0a504a833_5 (ball_cons sub39f0a504a833_6 (ball_cons sub39f0a504a833_7 (ball_cons sub39f0a504a833_8 (ball_cons sub39f0a504a833_9 (ball_nil))))))))))
def wordsExtra39f0a504a833 := inputWords wiresExtra39f0a504a833 25082033623 1191265477 pricesExtra39f0a504a833
def rootsExtra39f0a504a833 := initialStates wordsExtra39f0a504a833 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a28e28a38e3 10
theorem settingsExtra39f0a504a833 : checkInputs wiresExtra39f0a504a833 25082033623 1191265477 23890768146 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a28e28a38e3 10 pricesExtra39f0a504a833 wordsExtra39f0a504a833 = true := by decide +kernel
def child39f0a504a833B := rootsExtra39f0a504a833.flatMap (kidsLB 25082033623 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child39f0a504a833U := rootsExtra39f0a504a833.flatMap (kidsLU 25082033623 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
