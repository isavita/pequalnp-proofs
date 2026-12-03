import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra10be69aa6026 : List ℕ := [30, 1920, 503316480, 4363124996, 17452499984, 32246333570]
def pricesExtra10be69aa6026 : List (ℕ × ℕ) := [(32723437440, 9), (32220120990, 8), (32723435550, 8), (28360312474, 8), (511182750, 9), (32220120960, 7), (32723435520, 7), (511182720, 8), (28360312448, 7), (7866270, 8)]
private theorem sub10be69aa6026_0 : localRefute wiresExtra10be69aa6026 32723437440 8 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_1 : localRefute wiresExtra10be69aa6026 32220120990 7 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_2 : localRefute wiresExtra10be69aa6026 32723435550 7 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_3 : localRefute wiresExtra10be69aa6026 28360312474 7 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_4 : localRefute wiresExtra10be69aa6026 511182750 8 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_5 : localRefute wiresExtra10be69aa6026 32220120960 6 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_6 : localRefute wiresExtra10be69aa6026 32723435520 6 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_7 : localRefute wiresExtra10be69aa6026 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_8 : localRefute wiresExtra10be69aa6026 28360312448 6 1 := verifiedCut (by decide +kernel)
private theorem sub10be69aa6026_9 : localRefute wiresExtra10be69aa6026 7866270 7 1 := verifiedCut (by decide +kernel)
theorem validExtra10be69aa6026 : ∀ p ∈ pricesExtra10be69aa6026, localRefute wiresExtra10be69aa6026 p.1 (p.2-1) 1 := ball_cons sub10be69aa6026_0 (ball_cons sub10be69aa6026_1 (ball_cons sub10be69aa6026_2 (ball_cons sub10be69aa6026_3 (ball_cons sub10be69aa6026_4 (ball_cons sub10be69aa6026_5 (ball_cons sub10be69aa6026_6 (ball_cons sub10be69aa6026_7 (ball_cons sub10be69aa6026_8 (ball_cons sub10be69aa6026_9 (ball_nil))))))))))
def wordsExtra10be69aa6026 := inputWords wiresExtra10be69aa6026 32723437470 240125060 pricesExtra10be69aa6026
def rootsExtra10be69aa6026 := initialStates wordsExtra10be69aa6026 0xffffffffffffffffffffffff 0x820820820820820 0x8a38a38e18a28a1 10
theorem settingsExtra10be69aa6026 : checkInputs wiresExtra10be69aa6026 32723437470 240125060 32483312410 0xffffffffffffffffffffffff 0x820820820820820 0x8a38a38e18a28a1 10 pricesExtra10be69aa6026 wordsExtra10be69aa6026 = true := by decide +kernel
def child10be69aa6026B := rootsExtra10be69aa6026.flatMap (kidsLB 32723437470 0xffffffffffffffffffffffff 0x820820820820820 9)
def child10be69aa6026U := rootsExtra10be69aa6026.flatMap (kidsLU 32723437470 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
