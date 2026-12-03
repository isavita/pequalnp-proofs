import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra33c9be5cf274 : List ℕ := [58, 3712, 237568, 34087042, 136348168, 272696336, 552208416]
def pricesExtra33c9be5cf274 : List (ℕ × ℕ) := [(852172800, 7), (954207744, 7), (954433536, 7), (988286592, 8), (988520448, 8), (852176000, 8), (852172850, 8), (954207800, 8), (954433592, 8), (954437120, 8)]
private theorem sub33c9be5cf274_0 : localRefute wiresExtra33c9be5cf274 852172800 6 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_1 : localRefute wiresExtra33c9be5cf274 954207744 6 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_2 : localRefute wiresExtra33c9be5cf274 954433536 6 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_3 : localRefute wiresExtra33c9be5cf274 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_4 : localRefute wiresExtra33c9be5cf274 988520448 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_5 : localRefute wiresExtra33c9be5cf274 852176000 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_6 : localRefute wiresExtra33c9be5cf274 852172850 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_7 : localRefute wiresExtra33c9be5cf274 954207800 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_8 : localRefute wiresExtra33c9be5cf274 954433592 7 1 := verifiedCut (by decide +kernel)
private theorem sub33c9be5cf274_9 : localRefute wiresExtra33c9be5cf274 954437120 7 1 := verifiedCut (by decide +kernel)
theorem validExtra33c9be5cf274 : ∀ p ∈ pricesExtra33c9be5cf274, localRefute wiresExtra33c9be5cf274 p.1 (p.2-1) 1 := ball_cons sub33c9be5cf274_0 (ball_cons sub33c9be5cf274_1 (ball_cons sub33c9be5cf274_2 (ball_cons sub33c9be5cf274_3 (ball_cons sub33c9be5cf274_4 (ball_cons sub33c9be5cf274_5 (ball_cons sub33c9be5cf274_6 (ball_cons sub33c9be5cf274_7 (ball_cons sub33c9be5cf274_8 (ball_cons sub33c9be5cf274_9 (ball_nil))))))))))
def wordsExtra33c9be5cf274 := inputWords wiresExtra33c9be5cf274 988524218 717292704 pricesExtra33c9be5cf274
def rootsExtra33c9be5cf274 := initialStates wordsExtra33c9be5cf274 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e3 10
theorem settingsExtra33c9be5cf274 : checkInputs wiresExtra33c9be5cf274 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e3 10 pricesExtra33c9be5cf274 wordsExtra33c9be5cf274 = true := by decide +kernel
def child33c9be5cf274B := rootsExtra33c9be5cf274.flatMap (kidsLB 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child33c9be5cf274U := rootsExtra33c9be5cf274.flatMap (kidsLU 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
