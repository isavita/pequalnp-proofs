import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra804799ea1393 : List ℕ := [3904, 249856, 15990784, 17043520, 68174080, 136348160, 272696320, 545392640]
def pricesExtra804799ea1393 : List (ℕ × ℕ) := [(419534400, 7), (477103872, 7), (872631552, 7), (954433536, 7), (426086400, 7), (469878528, 7), (822287424, 7), (954207744, 7), (486659904, 8), (889412928, 8)]
private theorem sub804799ea1393_0 : localRefute wiresExtra804799ea1393 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_1 : localRefute wiresExtra804799ea1393 477103872 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_2 : localRefute wiresExtra804799ea1393 872631552 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_3 : localRefute wiresExtra804799ea1393 954433536 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_4 : localRefute wiresExtra804799ea1393 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_5 : localRefute wiresExtra804799ea1393 469878528 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_6 : localRefute wiresExtra804799ea1393 822287424 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_7 : localRefute wiresExtra804799ea1393 954207744 6 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_8 : localRefute wiresExtra804799ea1393 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem sub804799ea1393_9 : localRefute wiresExtra804799ea1393 889412928 7 1 := verifiedCut (by decide +kernel)
theorem validExtra804799ea1393 : ∀ p ∈ pricesExtra804799ea1393, localRefute wiresExtra804799ea1393 p.1 (p.2-1) 1 := ball_cons sub804799ea1393_0 (ball_cons sub804799ea1393_1 (ball_cons sub804799ea1393_2 (ball_cons sub804799ea1393_3 (ball_cons sub804799ea1393_4 (ball_cons sub804799ea1393_5 (ball_cons sub804799ea1393_6 (ball_cons sub804799ea1393_7 (ball_cons sub804799ea1393_8 (ball_cons sub804799ea1393_9 (ball_nil))))))))))
def wordsExtra804799ea1393 := inputWords wiresExtra804799ea1393 1039654720 768951360 pricesExtra804799ea1393
def rootsExtra804799ea1393 := initialStates wordsExtra804799ea1393 0xffffffffffffffffffffffff 0x820820820820820 0x8a28e38e38e38e3 10
theorem settingsExtra804799ea1393 : checkInputs wiresExtra804799ea1393 1039654720 768951360 270703360 0xffffffffffffffffffffffff 0x820820820820820 0x8a28e38e38e38e3 10 pricesExtra804799ea1393 wordsExtra804799ea1393 = true := by decide +kernel
def child804799ea1393B := rootsExtra804799ea1393.flatMap (kidsLB 1039654720 0xffffffffffffffffffffffff 0x820820820820820 9)
def child804799ea1393U := rootsExtra804799ea1393.flatMap (kidsLU 1039654720 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
