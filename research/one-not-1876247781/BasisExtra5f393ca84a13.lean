import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra5f393ca84a13 : List ℕ := [23, 94208, 6029312, 1090785281, 2181570562, 4363141124, 17452564496, 24696061952]
def pricesExtra5f393ca84a13 : List (ℕ × ℕ) := [(323825664, 7), (323825683, 8), (20724920320, 8), (391999488, 8), (22900985856, 6), (25082032151, 8), (369188886, 6), (19634061330, 6), (25087967255, 8), (19629416448, 5)]
private theorem sub5f393ca84a13_0 : localRefute wiresExtra5f393ca84a13 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_1 : localRefute wiresExtra5f393ca84a13 323825683 7 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_2 : localRefute wiresExtra5f393ca84a13 20724920320 7 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_3 : localRefute wiresExtra5f393ca84a13 391999488 7 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_4 : localRefute wiresExtra5f393ca84a13 22900985856 5 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_5 : localRefute wiresExtra5f393ca84a13 25082032151 7 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_6 : localRefute wiresExtra5f393ca84a13 369188886 5 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_7 : localRefute wiresExtra5f393ca84a13 19634061330 5 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_8 : localRefute wiresExtra5f393ca84a13 25087967255 7 1 := verifiedCut (by decide +kernel)
private theorem sub5f393ca84a13_9 : localRefute wiresExtra5f393ca84a13 19629416448 4 1 := verifiedCut (by decide +kernel)
theorem validExtra5f393ca84a13 : ∀ p ∈ pricesExtra5f393ca84a13, localRefute wiresExtra5f393ca84a13 p.1 (p.2-1) 1 := ball_cons sub5f393ca84a13_0 (ball_cons sub5f393ca84a13_1 (ball_cons sub5f393ca84a13_2 (ball_cons sub5f393ca84a13_3 (ball_cons sub5f393ca84a13_4 (ball_cons sub5f393ca84a13_5 (ball_cons sub5f393ca84a13_6 (ball_cons sub5f393ca84a13_7 (ball_cons sub5f393ca84a13_8 (ball_cons sub5f393ca84a13_9 (ball_nil))))))))))
def wordsExtra5f393ca84a13 := inputWords wiresExtra5f393ca84a13 25088061463 1196769285 pricesExtra5f393ca84a13
def rootsExtra5f393ca84a13 := initialStates wordsExtra5f393ca84a13 0x7ffffffffffffffffffffffff 0x820820820820820 0x9629248a48a28a3 10
theorem settingsExtra5f393ca84a13 : checkInputs wiresExtra5f393ca84a13 25088061463 1196769285 23891292178 0x7ffffffffffffffffffffffff 0x820820820820820 0x9629248a48a28a3 10 pricesExtra5f393ca84a13 wordsExtra5f393ca84a13 = true := by decide +kernel
def child5f393ca84a13B := rootsExtra5f393ca84a13.flatMap (kidsLB 25088061463 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child5f393ca84a13U := rootsExtra5f393ca84a13.flatMap (kidsLU 25088061463 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
