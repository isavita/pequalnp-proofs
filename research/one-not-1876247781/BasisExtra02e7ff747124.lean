import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra02e7ff747124 : List ℕ := [29, 118784, 486539264, 1090523137, 8724185096, 17448370192]
def pricesExtra02e7ff747124 : List (ℕ × ℕ) := [(31138631709, 7), (31625170944, 7), (5368729600, 4), (14176800781, 7), (22900985877, 7), (30534647836, 7), (5452615685, 6), (13958696973, 6), (14176800768, 6), (22548664341, 6)]
private theorem sub02e7ff747124_0 : localRefute wiresExtra02e7ff747124 31138631709 6 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_1 : localRefute wiresExtra02e7ff747124 31625170944 6 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_2 : localRefute wiresExtra02e7ff747124 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_3 : localRefute wiresExtra02e7ff747124 14176800781 6 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_4 : localRefute wiresExtra02e7ff747124 22900985877 6 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_5 : localRefute wiresExtra02e7ff747124 30534647836 6 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_6 : localRefute wiresExtra02e7ff747124 5452615685 5 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_7 : localRefute wiresExtra02e7ff747124 13958696973 5 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_8 : localRefute wiresExtra02e7ff747124 14176800768 5 1 := verifiedCut (by decide +kernel)
private theorem sub02e7ff747124_9 : localRefute wiresExtra02e7ff747124 22548664341 5 1 := verifiedCut (by decide +kernel)
theorem validExtra02e7ff747124 : ∀ p ∈ pricesExtra02e7ff747124, localRefute wiresExtra02e7ff747124 p.1 (p.2-1) 1 := ball_cons sub02e7ff747124_0 (ball_cons sub02e7ff747124_1 (ball_cons sub02e7ff747124_2 (ball_cons sub02e7ff747124_3 (ball_cons sub02e7ff747124_4 (ball_cons sub02e7ff747124_5 (ball_cons sub02e7ff747124_6 (ball_cons sub02e7ff747124_7 (ball_cons sub02e7ff747124_8 (ball_cons sub02e7ff747124_9 (ball_nil))))))))))
def wordsExtra02e7ff747124 := inputWords wiresExtra02e7ff747124 31625170973 1291927557 pricesExtra02e7ff747124
def rootsExtra02e7ff747124 := initialStates wordsExtra02e7ff747124 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a58a2 9
theorem settingsExtra02e7ff747124 : checkInputs wiresExtra02e7ff747124 31625170973 1291927557 30333243416 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a58a2 9 pricesExtra02e7ff747124 wordsExtra02e7ff747124 = true := by decide +kernel
def child02e7ff747124B := rootsExtra02e7ff747124.flatMap (kidsLB 31625170973 0xffffffffffffffff 0x820820820820820 8)
def child02e7ff747124U := rootsExtra02e7ff747124.flatMap (kidsLU 31625170973 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
