import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra411f3265a9e8 : List ℕ := [31, 126976, 266305, 532610, 2130440, 4260880, 5326100, 8126464]
def pricesExtra411f3265a9e8 : List (ℕ × ℕ) := [(83220, 5), (5768598, 7), (29127, 7), (1864128, 7), (124830, 8), (5244180, 5), (91542, 7), (1300, 4), (5326100, 6), (95703, 8)]
private theorem sub411f3265a9e8_0 : localRefute wiresExtra411f3265a9e8 83220 4 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_1 : localRefute wiresExtra411f3265a9e8 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_2 : localRefute wiresExtra411f3265a9e8 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_3 : localRefute wiresExtra411f3265a9e8 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_4 : localRefute wiresExtra411f3265a9e8 124830 7 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_5 : localRefute wiresExtra411f3265a9e8 5244180 4 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_6 : localRefute wiresExtra411f3265a9e8 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_7 : localRefute wiresExtra411f3265a9e8 1300 3 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_8 : localRefute wiresExtra411f3265a9e8 5326100 5 1 := verifiedCut (by decide +kernel)
private theorem sub411f3265a9e8_9 : localRefute wiresExtra411f3265a9e8 95703 7 1 := verifiedCut (by decide +kernel)
theorem validExtra411f3265a9e8 : ∀ p ∈ pricesExtra411f3265a9e8, localRefute wiresExtra411f3265a9e8 p.1 (p.2-1) 1 := ball_cons sub411f3265a9e8_0 (ball_cons sub411f3265a9e8_1 (ball_cons sub411f3265a9e8_2 (ball_cons sub411f3265a9e8_3 (ball_cons sub411f3265a9e8_4 (ball_cons sub411f3265a9e8_5 (ball_cons sub411f3265a9e8_6 (ball_cons sub411f3265a9e8_7 (ball_cons sub411f3265a9e8_8 (ball_cons sub411f3265a9e8_9 (ball_nil))))))))))
def wordsExtra411f3265a9e8 := inputWords wiresExtra411f3265a9e8 8255455 5588165 pricesExtra411f3265a9e8
def rootsExtra411f3265a9e8 := initialStates wordsExtra411f3265a9e8 0xfffffffffffffffffffffffff 0x820820820820820 0x8a49a39628e38e5 10
theorem settingsExtra411f3265a9e8 : checkInputs wiresExtra411f3265a9e8 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8a49a39628e38e5 10 pricesExtra411f3265a9e8 wordsExtra411f3265a9e8 = true := by decide +kernel
def child411f3265a9e8B := rootsExtra411f3265a9e8.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child411f3265a9e8U := rootsExtra411f3265a9e8.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
