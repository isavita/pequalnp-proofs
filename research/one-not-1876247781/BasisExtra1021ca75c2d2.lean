import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra1021ca75c2d2 : List ℕ := [221184, 905969664, 2181046400, 17448371200, 58049184000]
def pricesExtra1021ca75c2d2 : List (ℕ × ℕ) := [(56707206400, 7), (57982283136, 7), (58888031616, 7), (906194304, 8), (805309440, 4), (41439881600, 6), (54526160000, 7), (23991510400, 7), (40802347392, 5), (56706993408, 5)]
private theorem sub1021ca75c2d2_0 : localRefute wiresExtra1021ca75c2d2 56707206400 6 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_1 : localRefute wiresExtra1021ca75c2d2 57982283136 6 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_2 : localRefute wiresExtra1021ca75c2d2 58888031616 6 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_3 : localRefute wiresExtra1021ca75c2d2 906194304 7 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_4 : localRefute wiresExtra1021ca75c2d2 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_5 : localRefute wiresExtra1021ca75c2d2 41439881600 5 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_6 : localRefute wiresExtra1021ca75c2d2 54526160000 6 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_7 : localRefute wiresExtra1021ca75c2d2 23991510400 6 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_8 : localRefute wiresExtra1021ca75c2d2 40802347392 4 1 := verifiedCut (by decide +kernel)
private theorem sub1021ca75c2d2_9 : localRefute wiresExtra1021ca75c2d2 56706993408 4 1 := verifiedCut (by decide +kernel)
theorem validExtra1021ca75c2d2 : ∀ p ∈ pricesExtra1021ca75c2d2, localRefute wiresExtra1021ca75c2d2 p.1 (p.2-1) 1 := ball_cons sub1021ca75c2d2_0 (ball_cons sub1021ca75c2d2_1 (ball_cons sub1021ca75c2d2_2 (ball_cons sub1021ca75c2d2_3 (ball_cons sub1021ca75c2d2_4 (ball_cons sub1021ca75c2d2_5 (ball_cons sub1021ca75c2d2_6 (ball_cons sub1021ca75c2d2_7 (ball_cons sub1021ca75c2d2_8 (ball_cons sub1021ca75c2d2_9 (ball_nil))))))))))
def wordsExtra1021ca75c2d2 := inputWords wiresExtra1021ca75c2d2 58888252800 637617280 pricesExtra1021ca75c2d2
def rootsExtra1021ca75c2d2 := initialStates wordsExtra1021ca75c2d2 0x7fffffffffffffff 0x820820820820820 0x9248a28e58628a2 9
theorem settingsExtra1021ca75c2d2 : checkInputs wiresExtra1021ca75c2d2 58888252800 637617280 58250635520 0x7fffffffffffffff 0x820820820820820 0x9248a28e58628a2 9 pricesExtra1021ca75c2d2 wordsExtra1021ca75c2d2 = true := by decide +kernel
def child1021ca75c2d2B := rootsExtra1021ca75c2d2.flatMap (kidsLB 58888252800 0x7fffffffffffffff 0x820820820820820 8)
def child1021ca75c2d2U := rootsExtra1021ca75c2d2.flatMap (kidsLU 58888252800 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
