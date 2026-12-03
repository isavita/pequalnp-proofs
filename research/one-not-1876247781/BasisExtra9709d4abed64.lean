import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra9709d4abed64 : List ℕ := [3264, 208896, 13369344, 17043521, 272696336, 306783378, 855638016]
def pricesExtra9709d4abed64 : List (ℕ × ℕ) := [(838860850, 7), (839065650, 8), (838864050, 8), (13315250, 8), (855850227, 9), (869010675, 9), (212211, 8), (13581555, 9), (208050, 7), (839068850, 8)]
private theorem sub9709d4abed64_0 : localRefute wiresExtra9709d4abed64 838860850 6 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_1 : localRefute wiresExtra9709d4abed64 839065650 7 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_2 : localRefute wiresExtra9709d4abed64 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_3 : localRefute wiresExtra9709d4abed64 13315250 7 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_4 : localRefute wiresExtra9709d4abed64 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_5 : localRefute wiresExtra9709d4abed64 869010675 8 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_6 : localRefute wiresExtra9709d4abed64 212211 7 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_7 : localRefute wiresExtra9709d4abed64 13581555 8 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_8 : localRefute wiresExtra9709d4abed64 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub9709d4abed64_9 : localRefute wiresExtra9709d4abed64 839068850 7 1 := verifiedCut (by decide +kernel)
theorem validExtra9709d4abed64 : ∀ p ∈ pricesExtra9709d4abed64, localRefute wiresExtra9709d4abed64 p.1 (p.2-1) 1 := ball_cons sub9709d4abed64_0 (ball_cons sub9709d4abed64_1 (ball_cons sub9709d4abed64_2 (ball_cons sub9709d4abed64_3 (ball_cons sub9709d4abed64_4 (ball_cons sub9709d4abed64_5 (ball_cons sub9709d4abed64_6 (ball_cons sub9709d4abed64_7 (ball_cons sub9709d4abed64_8 (ball_cons sub9709d4abed64_9 (ball_nil))))))))))
def wordsExtra9709d4abed64 := inputWords wiresExtra9709d4abed64 869219571 600114401 pricesExtra9709d4abed64
def rootsExtra9709d4abed64 := initialStates wordsExtra9709d4abed64 0xffffffffffffffffffffffff 0x820820820820820 0x8a38628618a28a3 10
theorem settingsExtra9709d4abed64 : checkInputs wiresExtra9709d4abed64 869219571 600114401 269105170 0xffffffffffffffffffffffff 0x820820820820820 0x8a38628618a28a3 10 pricesExtra9709d4abed64 wordsExtra9709d4abed64 = true := by decide +kernel
def child9709d4abed64B := rootsExtra9709d4abed64.flatMap (kidsLB 869219571 0xffffffffffffffffffffffff 0x820820820820820 9)
def child9709d4abed64U := rootsExtra9709d4abed64.flatMap (kidsLU 869219571 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
