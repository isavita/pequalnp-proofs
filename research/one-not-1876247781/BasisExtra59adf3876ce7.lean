import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra59adf3876ce7 : List ℕ := [94208, 6029312, 1074008151, 2148016258, 4296032516, 17184130064, 24696061952]
def pricesExtra59adf3876ce7 : List (ℕ × ℕ) := [(29127, 7), (6030807, 8), (95703, 8), (7516221895, 8), (1864135, 8), (20406154451, 8), (7518056896, 8), (23622411670, 8), (23628088726, 8), (5858710, 8)]
private theorem sub59adf3876ce7_0 : localRefute wiresExtra59adf3876ce7 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_1 : localRefute wiresExtra59adf3876ce7 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_2 : localRefute wiresExtra59adf3876ce7 95703 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_3 : localRefute wiresExtra59adf3876ce7 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_4 : localRefute wiresExtra59adf3876ce7 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_5 : localRefute wiresExtra59adf3876ce7 20406154451 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_6 : localRefute wiresExtra59adf3876ce7 7518056896 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_7 : localRefute wiresExtra59adf3876ce7 23622411670 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_8 : localRefute wiresExtra59adf3876ce7 23628088726 7 1 := verifiedCut (by decide +kernel)
private theorem sub59adf3876ce7_9 : localRefute wiresExtra59adf3876ce7 5858710 7 1 := verifiedCut (by decide +kernel)
theorem validExtra59adf3876ce7 : ∀ p ∈ pricesExtra59adf3876ce7, localRefute wiresExtra59adf3876ce7 p.1 (p.2-1) 1 := ball_cons sub59adf3876ce7_0 (ball_cons sub59adf3876ce7_1 (ball_cons sub59adf3876ce7_2 (ball_cons sub59adf3876ce7_3 (ball_cons sub59adf3876ce7_4 (ball_cons sub59adf3876ce7_5 (ball_cons sub59adf3876ce7_6 (ball_cons sub59adf3876ce7_7 (ball_cons sub59adf3876ce7_8 (ball_cons sub59adf3876ce7_9 (ball_nil))))))))))
def wordsExtra59adf3876ce7 := inputWords wiresExtra59adf3876ce7 24702186967 1079329989 pricesExtra59adf3876ce7
def rootsExtra59adf3876ce7 := initialStates wordsExtra59adf3876ce7 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10
theorem settingsExtra59adf3876ce7 : checkInputs wiresExtra59adf3876ce7 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10 pricesExtra59adf3876ce7 wordsExtra59adf3876ce7 = true := by decide +kernel
def child59adf3876ce7B := rootsExtra59adf3876ce7.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child59adf3876ce7U := rootsExtra59adf3876ce7.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
