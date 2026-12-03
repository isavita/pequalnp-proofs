import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra80223ba27563 : List ℕ := [118784, 7602176, 1090787136, 4363141376, 8726282752, 17452565504, 31138512896]
def pricesExtra80223ba27563 : List (ℕ × ℕ) := [(419534400, 7), (494143296, 8), (486659904, 8), (426088000, 8), (27263080000, 8), (14180209472, 8), (27269632000, 8), (30534649600, 8), (30541874944, 8), (477218560, 8)]
private theorem sub80223ba27563_0 : localRefute wiresExtra80223ba27563 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_1 : localRefute wiresExtra80223ba27563 494143296 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_2 : localRefute wiresExtra80223ba27563 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_3 : localRefute wiresExtra80223ba27563 426088000 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_4 : localRefute wiresExtra80223ba27563 27263080000 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_5 : localRefute wiresExtra80223ba27563 14180209472 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_6 : localRefute wiresExtra80223ba27563 27269632000 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_7 : localRefute wiresExtra80223ba27563 30534649600 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_8 : localRefute wiresExtra80223ba27563 30541874944 7 1 := verifiedCut (by decide +kernel)
private theorem sub80223ba27563_9 : localRefute wiresExtra80223ba27563 477218560 7 1 := verifiedCut (by decide +kernel)
theorem validExtra80223ba27563 : ∀ p ∈ pricesExtra80223ba27563, localRefute wiresExtra80223ba27563 p.1 (p.2-1) 1 := ball_cons sub80223ba27563_0 (ball_cons sub80223ba27563_1 (ball_cons sub80223ba27563_2 (ball_cons sub80223ba27563_3 (ball_cons sub80223ba27563_4 (ball_cons sub80223ba27563_5 (ball_cons sub80223ba27563_6 (ball_cons sub80223ba27563_7 (ball_cons sub80223ba27563_8 (ball_cons sub80223ba27563_9 (ball_nil))))))))))
def wordsExtra80223ba27563 := inputWords wiresExtra80223ba27563 31632774976 1297433664 pricesExtra80223ba27563
def rootsExtra80223ba27563 := initialStates wordsExtra80223ba27563 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10
theorem settingsExtra80223ba27563 : checkInputs wiresExtra80223ba27563 31632774976 1297433664 30335341312 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10 pricesExtra80223ba27563 wordsExtra80223ba27563 = true := by decide +kernel
def child80223ba27563B := rootsExtra80223ba27563.flatMap (kidsLB 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child80223ba27563U := rootsExtra80223ba27563.flatMap (kidsLU 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
