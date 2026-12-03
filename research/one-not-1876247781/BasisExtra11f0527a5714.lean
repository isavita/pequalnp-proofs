import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra11f0527a5714 : List ℕ := [51, 208896, 13369344, 1074008129, 2148016258, 17184130064, 54769354784]
def pricesExtra11f0527a5714 : List (ℕ × ℕ) := [(52613553265, 7), (53700201650, 7), (37581109475, 7), (54774414528, 8), (13315250, 8), (13372659, 8), (37590284480, 7), (54761045235, 8), (54774205683, 8), (13110450, 7)]
private theorem sub11f0527a5714_0 : localRefute wiresExtra11f0527a5714 52613553265 6 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_1 : localRefute wiresExtra11f0527a5714 53700201650 6 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_2 : localRefute wiresExtra11f0527a5714 37581109475 6 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_3 : localRefute wiresExtra11f0527a5714 54774414528 7 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_4 : localRefute wiresExtra11f0527a5714 13315250 7 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_5 : localRefute wiresExtra11f0527a5714 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_6 : localRefute wiresExtra11f0527a5714 37590284480 6 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_7 : localRefute wiresExtra11f0527a5714 54761045235 7 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_8 : localRefute wiresExtra11f0527a5714 54774205683 7 1 := verifiedCut (by decide +kernel)
private theorem sub11f0527a5714_9 : localRefute wiresExtra11f0527a5714 13110450 6 1 := verifiedCut (by decide +kernel)
theorem validExtra11f0527a5714 : ∀ p ∈ pricesExtra11f0527a5714, localRefute wiresExtra11f0527a5714 p.1 (p.2-1) 1 := ball_cons sub11f0527a5714_0 (ball_cons sub11f0527a5714_1 (ball_cons sub11f0527a5714_2 (ball_cons sub11f0527a5714_3 (ball_cons sub11f0527a5714_4 (ball_cons sub11f0527a5714_5 (ball_cons sub11f0527a5714_6 (ball_cons sub11f0527a5714_7 (ball_cons sub11f0527a5714_8 (ball_cons sub11f0527a5714_9 (ball_nil))))))))))
def wordsExtra11f0527a5714 := inputWords wiresExtra11f0527a5714 54774414579 1086653665 pricesExtra11f0527a5714
def rootsExtra11f0527a5714 := initialStates wordsExtra11f0527a5714 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a38a28a38e3 10
theorem settingsExtra11f0527a5714 : checkInputs wiresExtra11f0527a5714 54774414579 1086653665 53687760914 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a38a28a38e3 10 pricesExtra11f0527a5714 wordsExtra11f0527a5714 = true := by decide +kernel
def child11f0527a5714B := rootsExtra11f0527a5714.flatMap (kidsLB 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child11f0527a5714U := rootsExtra11f0527a5714.flatMap (kidsLU 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
