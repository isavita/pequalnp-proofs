import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5dff1601e7ba : List ℕ := [31, 126976, 266305, 532610, 1065220, 4260880, 8159752]
def pricesExtra5dff1601e7ba : List (ℕ × ℕ) := [(7722845, 9), (3994560, 7), (7866270, 7), (29127, 7), (91542, 7), (6030807, 8), (6124992, 8), (3994575, 8), (7989150, 8), (8128479, 8)]
private theorem sub5dff1601e7ba_0 : localRefute wiresExtra5dff1601e7ba 7722845 8 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_1 : localRefute wiresExtra5dff1601e7ba 3994560 6 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_2 : localRefute wiresExtra5dff1601e7ba 7866270 6 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_3 : localRefute wiresExtra5dff1601e7ba 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_4 : localRefute wiresExtra5dff1601e7ba 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_5 : localRefute wiresExtra5dff1601e7ba 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_6 : localRefute wiresExtra5dff1601e7ba 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_7 : localRefute wiresExtra5dff1601e7ba 3994575 7 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_8 : localRefute wiresExtra5dff1601e7ba 7989150 7 1 := verifiedCut (by decide +kernel)
private theorem sub5dff1601e7ba_9 : localRefute wiresExtra5dff1601e7ba 8128479 7 1 := verifiedCut (by decide +kernel)
theorem validExtra5dff1601e7ba : ∀ p ∈ pricesExtra5dff1601e7ba, localRefute wiresExtra5dff1601e7ba p.1 (p.2-1) 1 := ball_cons sub5dff1601e7ba_0 (ball_cons sub5dff1601e7ba_1 (ball_cons sub5dff1601e7ba_2 (ball_cons sub5dff1601e7ba_3 (ball_cons sub5dff1601e7ba_4 (ball_cons sub5dff1601e7ba_5 (ball_cons sub5dff1601e7ba_6 (ball_cons sub5dff1601e7ba_7 (ball_cons sub5dff1601e7ba_8 (ball_cons sub5dff1601e7ba_9 (ball_nil))))))))))
def wordsExtra5dff1601e7ba := inputWords wiresExtra5dff1601e7ba 8255455 5588165 pricesExtra5dff1601e7ba
def rootsExtra5dff1601e7ba := initialStates wordsExtra5dff1601e7ba 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a38e38e1 10
theorem settingsExtra5dff1601e7ba : checkInputs wiresExtra5dff1601e7ba 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a38e38e1 10 pricesExtra5dff1601e7ba wordsExtra5dff1601e7ba = true := by decide +kernel
def child5dff1601e7baB := rootsExtra5dff1601e7ba.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child5dff1601e7baU := rootsExtra5dff1601e7ba.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
