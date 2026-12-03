import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra0591a06f3682 : List ℕ := [23, 94208, 6029312, 2148016258, 4296032516, 17184130064, 18258138193, 24696061952]
def pricesExtra0591a06f3682 : List (ℕ × ℕ) := [(87381, 8), (18253681728, 5), (1864128, 7), (7516221895, 8), (6030807, 8), (24696157632, 8), (22554170688, 8), (70737, 5), (22548665664, 7), (24696157655, 9)]
private theorem sub0591a06f3682_0 : localRefute wiresExtra0591a06f3682 87381 7 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_1 : localRefute wiresExtra0591a06f3682 18253681728 4 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_2 : localRefute wiresExtra0591a06f3682 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_3 : localRefute wiresExtra0591a06f3682 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_4 : localRefute wiresExtra0591a06f3682 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_5 : localRefute wiresExtra0591a06f3682 24696157632 7 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_6 : localRefute wiresExtra0591a06f3682 22554170688 7 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_7 : localRefute wiresExtra0591a06f3682 70737 4 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_8 : localRefute wiresExtra0591a06f3682 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem sub0591a06f3682_9 : localRefute wiresExtra0591a06f3682 24696157655 8 1 := verifiedCut (by decide +kernel)
theorem validExtra0591a06f3682 : ∀ p ∈ pricesExtra0591a06f3682, localRefute wiresExtra0591a06f3682 p.1 (p.2-1) 1 := ball_cons sub0591a06f3682_0 (ball_cons sub0591a06f3682_1 (ball_cons sub0591a06f3682_2 (ball_cons sub0591a06f3682_3 (ball_cons sub0591a06f3682_4 (ball_cons sub0591a06f3682_5 (ball_cons sub0591a06f3682_6 (ball_cons sub0591a06f3682_7 (ball_cons sub0591a06f3682_8 (ball_cons sub0591a06f3682_9 (ball_nil))))))))))
def wordsExtra0591a06f3682 := inputWords wiresExtra0591a06f3682 24702186967 1079329989 pricesExtra0591a06f3682
def rootsExtra0591a06f3682 := initialStates wordsExtra0591a06f3682 0x7ffffffffffffffffffffffff 0x820820820820820 0x8639628a28a3962 10
theorem settingsExtra0591a06f3682 : checkInputs wiresExtra0591a06f3682 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8639628a28a3962 10 pricesExtra0591a06f3682 wordsExtra0591a06f3682 = true := by decide +kernel
def child0591a06f3682B := rootsExtra0591a06f3682.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child0591a06f3682U := rootsExtra0591a06f3682.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
