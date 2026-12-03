import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5275c36021f4 : List ℕ := [3648, 233472, 14942208, 17043521, 272696336, 409044504, 956301312]
def pricesExtra5275c36021f4 : List (ℕ × ℕ) := [(939524152, 7), (939527736, 8), (939753528, 8), (956538489, 9), (954437176, 9), (971247225, 9), (954207800, 8), (954433592, 8), (939757112, 8), (954204216, 7)]
private theorem sub5275c36021f4_0 : localRefute wiresExtra5275c36021f4 939524152 6 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_1 : localRefute wiresExtra5275c36021f4 939527736 7 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_2 : localRefute wiresExtra5275c36021f4 939753528 7 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_3 : localRefute wiresExtra5275c36021f4 956538489 8 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_4 : localRefute wiresExtra5275c36021f4 954437176 8 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_5 : localRefute wiresExtra5275c36021f4 971247225 8 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_6 : localRefute wiresExtra5275c36021f4 954207800 7 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_7 : localRefute wiresExtra5275c36021f4 954433592 7 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_8 : localRefute wiresExtra5275c36021f4 939757112 7 1 := verifiedCut (by decide +kernel)
private theorem sub5275c36021f4_9 : localRefute wiresExtra5275c36021f4 954204216 6 1 := verifiedCut (by decide +kernel)
theorem validExtra5275c36021f4 : ∀ p ∈ pricesExtra5275c36021f4, localRefute wiresExtra5275c36021f4 p.1 (p.2-1) 1 := ball_cons sub5275c36021f4_0 (ball_cons sub5275c36021f4_1 (ball_cons sub5275c36021f4_2 (ball_cons sub5275c36021f4_3 (ball_cons sub5275c36021f4_4 (ball_cons sub5275c36021f4_5 (ball_cons sub5275c36021f4_6 (ball_cons sub5275c36021f4_7 (ball_cons sub5275c36021f4_8 (ball_cons sub5275c36021f4_9 (ball_nil))))))))))
def wordsExtra5275c36021f4 := inputWords wiresExtra5275c36021f4 971480697 700777569 pricesExtra5275c36021f4
def rootsExtra5275c36021f4 := initialStates wordsExtra5275c36021f4 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28618628a3 10
theorem settingsExtra5275c36021f4 : checkInputs wiresExtra5275c36021f4 971480697 700777569 270703128 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28618628a3 10 pricesExtra5275c36021f4 wordsExtra5275c36021f4 = true := by decide +kernel
def child5275c36021f4B := rootsExtra5275c36021f4.flatMap (kidsLB 971480697 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child5275c36021f4U := rootsExtra5275c36021f4.flatMap (kidsLU 971480697 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
