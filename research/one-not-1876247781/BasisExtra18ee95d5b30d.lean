import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra18ee95d5b30d : List ℕ := [23, 94208, 532610, 4260880, 6033473]
def pricesExtra18ee95d5b30d : List (ℕ × ℕ) := [(1864128, 7), (6030807, 8), (91542, 8), (5592405, 8), (29127, 8), (6124992, 8), (1864135, 8), (5768598, 8), (95703, 8), (5858710, 8)]
private theorem sub18ee95d5b30d_0 : localRefute wiresExtra18ee95d5b30d 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_1 : localRefute wiresExtra18ee95d5b30d 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_2 : localRefute wiresExtra18ee95d5b30d 91542 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_3 : localRefute wiresExtra18ee95d5b30d 5592405 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_4 : localRefute wiresExtra18ee95d5b30d 29127 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_5 : localRefute wiresExtra18ee95d5b30d 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_6 : localRefute wiresExtra18ee95d5b30d 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_7 : localRefute wiresExtra18ee95d5b30d 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_8 : localRefute wiresExtra18ee95d5b30d 95703 7 1 := verifiedCut (by decide +kernel)
private theorem sub18ee95d5b30d_9 : localRefute wiresExtra18ee95d5b30d 5858710 7 1 := verifiedCut (by decide +kernel)
theorem validExtra18ee95d5b30d : ∀ p ∈ pricesExtra18ee95d5b30d, localRefute wiresExtra18ee95d5b30d p.1 (p.2-1) 1 := ball_cons sub18ee95d5b30d_0 (ball_cons sub18ee95d5b30d_1 (ball_cons sub18ee95d5b30d_2 (ball_cons sub18ee95d5b30d_3 (ball_cons sub18ee95d5b30d_4 (ball_cons sub18ee95d5b30d_5 (ball_cons sub18ee95d5b30d_6 (ball_cons sub18ee95d5b30d_7 (ball_cons sub18ee95d5b30d_8 (ball_cons sub18ee95d5b30d_9 (ball_nil))))))))))
def wordsExtra18ee95d5b30d := inputWords wiresExtra18ee95d5b30d 6125015 5588165 pricesExtra18ee95d5b30d
def rootsExtra18ee95d5b30d := initialStates wordsExtra18ee95d5b30d 0xfffffffffffffff 0x820820820820820 0x861861861861862 9
theorem settingsExtra18ee95d5b30d : checkInputs wiresExtra18ee95d5b30d 6125015 5588165 536850 0xfffffffffffffff 0x820820820820820 0x861861861861862 9 pricesExtra18ee95d5b30d wordsExtra18ee95d5b30d = true := by decide +kernel
def child18ee95d5b30dB := rootsExtra18ee95d5b30d.flatMap (kidsLB 6125015 0xfffffffffffffff 0x820820820820820 8)
def child18ee95d5b30dU := rootsExtra18ee95d5b30d.flatMap (kidsLU 6125015 0xfffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
