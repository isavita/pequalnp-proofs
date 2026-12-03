import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra56b3a6ace79e : List ℕ := [3392, 217088, 5185224960, 17452565504, 34905131008, 56908316672]
def pricesExtra56b3a6ace79e : List (ℕ × ℕ) := [(22906490880, 8), (903306560, 8), (56922430784, 9), (53448478720, 8), (22900987200, 8), (57797726208, 8), (57811619840, 8), (357913920, 7), (22554170688, 8), (357912576, 6)]
private theorem sub56b3a6ace79e_0 : localRefute wiresExtra56b3a6ace79e 22906490880 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_1 : localRefute wiresExtra56b3a6ace79e 903306560 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_2 : localRefute wiresExtra56b3a6ace79e 56922430784 8 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_3 : localRefute wiresExtra56b3a6ace79e 53448478720 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_4 : localRefute wiresExtra56b3a6ace79e 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_5 : localRefute wiresExtra56b3a6ace79e 57797726208 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_6 : localRefute wiresExtra56b3a6ace79e 57811619840 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_7 : localRefute wiresExtra56b3a6ace79e 357913920 6 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_8 : localRefute wiresExtra56b3a6ace79e 22554170688 7 1 := verifiedCut (by decide +kernel)
private theorem sub56b3a6ace79e_9 : localRefute wiresExtra56b3a6ace79e 357912576 5 1 := verifiedCut (by decide +kernel)
theorem validExtra56b3a6ace79e : ∀ p ∈ pricesExtra56b3a6ace79e, localRefute wiresExtra56b3a6ace79e p.1 (p.2-1) 1 := ball_cons sub56b3a6ace79e_0 (ball_cons sub56b3a6ace79e_1 (ball_cons sub56b3a6ace79e_2 (ball_cons sub56b3a6ace79e_3 (ball_cons sub56b3a6ace79e_4 (ball_cons sub56b3a6ace79e_5 (ball_cons sub56b3a6ace79e_6 (ball_cons sub56b3a6ace79e_7 (ball_cons sub56b3a6ace79e_8 (ball_cons sub56b3a6ace79e_9 (ball_nil))))))))))
def wordsExtra56b3a6ace79e := inputWords wiresExtra56b3a6ace79e 57811623232 1708475456 pricesExtra56b3a6ace79e
def rootsExtra56b3a6ace79e := initialStates wordsExtra56b3a6ace79e 0xffffffffffffffffffffffff 0x820820820820820 0x9228e28a28a18a2 10
theorem settingsExtra56b3a6ace79e : checkInputs wiresExtra56b3a6ace79e 57811623232 1708475456 56103147776 0xffffffffffffffffffffffff 0x820820820820820 0x9228e28a28a18a2 10 pricesExtra56b3a6ace79e wordsExtra56b3a6ace79e = true := by decide +kernel
def child56b3a6ace79eB := rootsExtra56b3a6ace79e.flatMap (kidsLB 57811623232 0xffffffffffffffffffffffff 0x820820820820820 9)
def child56b3a6ace79eU := rootsExtra56b3a6ace79e.flatMap (kidsLU 57811623232 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
