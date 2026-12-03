import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra493610910691 : List ℕ := [3712, 237568, 34087040, 272696320, 545499136, 973078528]
def pricesExtra493610910691 : List (ℕ × ℕ) := [(954433536, 7), (988286592, 8), (954437120, 8), (852172800, 7), (408944640, 4), (954207744, 6), (443025024, 6), (988520448, 7), (954204160, 5), (852176000, 8)]
private theorem sub493610910691_0 : localRefute wiresExtra493610910691 954433536 6 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_1 : localRefute wiresExtra493610910691 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_2 : localRefute wiresExtra493610910691 954437120 7 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_3 : localRefute wiresExtra493610910691 852172800 6 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_4 : localRefute wiresExtra493610910691 408944640 3 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_5 : localRefute wiresExtra493610910691 954207744 5 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_6 : localRefute wiresExtra493610910691 443025024 5 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_7 : localRefute wiresExtra493610910691 988520448 6 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_8 : localRefute wiresExtra493610910691 954204160 4 1 := verifiedCut (by decide +kernel)
private theorem sub493610910691_9 : localRefute wiresExtra493610910691 852176000 7 1 := verifiedCut (by decide +kernel)
theorem validExtra493610910691 : ∀ p ∈ pricesExtra493610910691, localRefute wiresExtra493610910691 p.1 (p.2-1) 1 := ball_cons sub493610910691_0 (ball_cons sub493610910691_1 (ball_cons sub493610910691_2 (ball_cons sub493610910691_3 (ball_cons sub493610910691_4 (ball_cons sub493610910691_5 (ball_cons sub493610910691_6 (ball_cons sub493610910691_7 (ball_cons sub493610910691_8 (ball_cons sub493610910691_9 (ball_nil))))))))))
def wordsExtra493610910691 := inputWords wiresExtra493610910691 988524160 717292672 pricesExtra493610910691
def rootsExtra493610910691 := initialStates wordsExtra493610910691 0xffffffffffffffff 0x820820820820820 0x8648a38e58a1862 9
theorem settingsExtra493610910691 : checkInputs wiresExtra493610910691 988524160 717292672 271231488 0xffffffffffffffff 0x820820820820820 0x8648a38e58a1862 9 pricesExtra493610910691 wordsExtra493610910691 = true := by decide +kernel
def child493610910691B := rootsExtra493610910691.flatMap (kidsLB 988524160 0xffffffffffffffff 0x820820820820820 8)
def child493610910691U := rootsExtra493610910691.flatMap (kidsLU 988524160 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
