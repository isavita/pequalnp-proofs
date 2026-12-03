import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra22a80182b9f3 : List ℕ := [50, 3200, 268502032, 537004064, 838860800]
def pricesExtra22a80182b9f3 : List (ℕ × ℕ) := [(839065650, 7), (302064768, 5), (208050, 6), (839068800, 6), (302063634, 5), (302064786, 6), (302063616, 4), (570427554, 5), (196656, 4), (805502976, 4)]
private theorem sub22a80182b9f3_0 : localRefute wiresExtra22a80182b9f3 839065650 6 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_1 : localRefute wiresExtra22a80182b9f3 302064768 4 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_2 : localRefute wiresExtra22a80182b9f3 208050 5 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_3 : localRefute wiresExtra22a80182b9f3 839068800 5 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_4 : localRefute wiresExtra22a80182b9f3 302063634 4 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_5 : localRefute wiresExtra22a80182b9f3 302064786 5 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_6 : localRefute wiresExtra22a80182b9f3 302063616 3 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_7 : localRefute wiresExtra22a80182b9f3 570427554 4 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_8 : localRefute wiresExtra22a80182b9f3 196656 3 1 := verifiedCut (by decide +kernel)
private theorem sub22a80182b9f3_9 : localRefute wiresExtra22a80182b9f3 805502976 3 1 := verifiedCut (by decide +kernel)
theorem validExtra22a80182b9f3 : ∀ p ∈ pricesExtra22a80182b9f3, localRefute wiresExtra22a80182b9f3 p.1 (p.2-1) 1 := ball_cons sub22a80182b9f3_0 (ball_cons sub22a80182b9f3_1 (ball_cons sub22a80182b9f3_2 (ball_cons sub22a80182b9f3_3 (ball_cons sub22a80182b9f3_4 (ball_cons sub22a80182b9f3_5 (ball_cons sub22a80182b9f3_6 (ball_cons sub22a80182b9f3_7 (ball_cons sub22a80182b9f3_8 (ball_cons sub22a80182b9f3_9 (ball_nil))))))))))
def wordsExtra22a80182b9f3 := inputWords wiresExtra22a80182b9f3 839068850 570492064 pricesExtra22a80182b9f3
def rootsExtra22a80182b9f3 := initialStates wordsExtra22a80182b9f3 0xfffffffff 0x820820820820820 0x9248e48a38a28e1 8
theorem settingsExtra22a80182b9f3 : checkInputs wiresExtra22a80182b9f3 839068850 570492064 268576786 0xfffffffff 0x820820820820820 0x9248e48a38a28e1 8 pricesExtra22a80182b9f3 wordsExtra22a80182b9f3 = true := by decide +kernel
def child22a80182b9f3B := rootsExtra22a80182b9f3.flatMap (kidsLB 839068850 0xfffffffff 0x820820820820820 7)
def child22a80182b9f3U := rootsExtra22a80182b9f3.flatMap (kidsLU 839068850 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
