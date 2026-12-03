import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3464931a70b0 : List ℕ := [13107200, 272630784, 306709632, 838860800]
def pricesExtra3464931a70b0 : List (ℕ × ℕ) := [(13110400, 5), (579340416, 5), (306709632, 5), (8915072, 4), (805309440, 4), (851968000, 5), (838864000, 4), (817892352, 5), (306708480, 4), (4719744, 2)]
private theorem sub3464931a70b0_0 : localRefute wiresExtra3464931a70b0 13110400 4 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_1 : localRefute wiresExtra3464931a70b0 579340416 4 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_2 : localRefute wiresExtra3464931a70b0 306709632 4 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_3 : localRefute wiresExtra3464931a70b0 8915072 3 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_4 : localRefute wiresExtra3464931a70b0 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_5 : localRefute wiresExtra3464931a70b0 851968000 4 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_6 : localRefute wiresExtra3464931a70b0 838864000 3 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_7 : localRefute wiresExtra3464931a70b0 817892352 4 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_8 : localRefute wiresExtra3464931a70b0 306708480 3 1 := verifiedCut (by decide +kernel)
private theorem sub3464931a70b0_9 : localRefute wiresExtra3464931a70b0 4719744 1 1 := verifiedCut (by decide +kernel)
theorem validExtra3464931a70b0 : ∀ p ∈ pricesExtra3464931a70b0, localRefute wiresExtra3464931a70b0 p.1 (p.2-1) 1 := ball_cons sub3464931a70b0_0 (ball_cons sub3464931a70b0_1 (ball_cons sub3464931a70b0_2 (ball_cons sub3464931a70b0_3 (ball_cons sub3464931a70b0_4 (ball_cons sub3464931a70b0_5 (ball_cons sub3464931a70b0_6 (ball_cons sub3464931a70b0_7 (ball_cons sub3464931a70b0_8 (ball_cons sub3464931a70b0_9 (ball_nil))))))))))
def wordsExtra3464931a70b0 := inputWords wiresExtra3464931a70b0 851971200 583009408 pricesExtra3464931a70b0
def rootsExtra3464931a70b0 := initialStates wordsExtra3464931a70b0 0x3ffff 0x820820820820820 0x9638a38a38e28a2 7
theorem settingsExtra3464931a70b0 : checkInputs wiresExtra3464931a70b0 851971200 583009408 268961792 0x3ffff 0x820820820820820 0x9638a38a38e28a2 7 pricesExtra3464931a70b0 wordsExtra3464931a70b0 = true := by decide +kernel
def child3464931a70b0B := rootsExtra3464931a70b0.flatMap (kidsLB 851971200 0x3ffff 0x820820820820820 6)
def child3464931a70b0U := rootsExtra3464931a70b0.flatMap (kidsLU 851971200 0x3ffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
