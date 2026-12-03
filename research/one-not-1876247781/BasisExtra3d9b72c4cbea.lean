import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3d9b72c4cbea : List ℕ := [54, 3456, 221184, 14155776, 68174084, 272696336, 306783378, 545392672]
def pricesExtra3d9b72c4cbea : List (ℕ × ℕ) := [(302064786, 6), (306708480, 4), (852176000, 8), (374957440, 8), (374867350, 8), (851971250, 8), (852172850, 8), (906194304, 8), (306709650, 6), (306783360, 6)]
private theorem sub3d9b72c4cbea_0 : localRefute wiresExtra3d9b72c4cbea 302064786 5 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_1 : localRefute wiresExtra3d9b72c4cbea 306708480 3 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_2 : localRefute wiresExtra3d9b72c4cbea 852176000 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_3 : localRefute wiresExtra3d9b72c4cbea 374957440 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_4 : localRefute wiresExtra3d9b72c4cbea 374867350 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_5 : localRefute wiresExtra3d9b72c4cbea 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_6 : localRefute wiresExtra3d9b72c4cbea 852172850 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_7 : localRefute wiresExtra3d9b72c4cbea 906194304 7 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_8 : localRefute wiresExtra3d9b72c4cbea 306709650 5 1 := verifiedCut (by decide +kernel)
private theorem sub3d9b72c4cbea_9 : localRefute wiresExtra3d9b72c4cbea 306783360 5 1 := verifiedCut (by decide +kernel)
theorem validExtra3d9b72c4cbea : ∀ p ∈ pricesExtra3d9b72c4cbea, localRefute wiresExtra3d9b72c4cbea p.1 (p.2-1) 1 := ball_cons sub3d9b72c4cbea_0 (ball_cons sub3d9b72c4cbea_1 (ball_cons sub3d9b72c4cbea_2 (ball_cons sub3d9b72c4cbea_3 (ball_cons sub3d9b72c4cbea_4 (ball_cons sub3d9b72c4cbea_5 (ball_cons sub3d9b72c4cbea_6 (ball_cons sub3d9b72c4cbea_7 (ball_cons sub3d9b72c4cbea_8 (ball_cons sub3d9b72c4cbea_9 (ball_nil))))))))))
def wordsExtra3d9b72c4cbea := inputWords wiresExtra3d9b72c4cbea 920350134 651248804 pricesExtra3d9b72c4cbea
def rootsExtra3d9b72c4cbea := initialStates wordsExtra3d9b72c4cbea 0xffffffffffffffffffffffff 0x820820820820820 0x9248a28a28a29a4 10
theorem settingsExtra3d9b72c4cbea : checkInputs wiresExtra3d9b72c4cbea 920350134 651248804 269101330 0xffffffffffffffffffffffff 0x820820820820820 0x9248a28a28a29a4 10 pricesExtra3d9b72c4cbea wordsExtra3d9b72c4cbea = true := by decide +kernel
def child3d9b72c4cbeaB := rootsExtra3d9b72c4cbea.flatMap (kidsLB 920350134 0xffffffffffffffffffffffff 0x820820820820820 9)
def child3d9b72c4cbeaU := rootsExtra3d9b72c4cbea.flatMap (kidsLU 920350134 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
