import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra9c234bede405 : List ℕ := [1856, 118784, 68174109, 136348168, 272696336, 486539264]
def pricesExtra9c234bede405 : List (ℕ × ℕ) := [(5591061, 6), (494260253, 8), (426086400, 7), (7722845, 8), (357913920, 8), (7720989, 7), (5592405, 7), (357912597, 7), (426086425, 8), (357913941, 8)]
private theorem sub9c234bede405_0 : localRefute wiresExtra9c234bede405 5591061 5 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_1 : localRefute wiresExtra9c234bede405 494260253 7 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_2 : localRefute wiresExtra9c234bede405 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_3 : localRefute wiresExtra9c234bede405 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_4 : localRefute wiresExtra9c234bede405 357913920 7 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_5 : localRefute wiresExtra9c234bede405 7720989 6 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_6 : localRefute wiresExtra9c234bede405 5592405 6 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_7 : localRefute wiresExtra9c234bede405 357912597 6 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_8 : localRefute wiresExtra9c234bede405 426086425 7 1 := verifiedCut (by decide +kernel)
private theorem sub9c234bede405_9 : localRefute wiresExtra9c234bede405 357913941 7 1 := verifiedCut (by decide +kernel)
theorem validExtra9c234bede405 : ∀ p ∈ pricesExtra9c234bede405, localRefute wiresExtra9c234bede405 p.1 (p.2-1) 1 := ball_cons sub9c234bede405_0 (ball_cons sub9c234bede405_1 (ball_cons sub9c234bede405_2 (ball_cons sub9c234bede405_3 (ball_cons sub9c234bede405_4 (ball_cons sub9c234bede405_5 (ball_cons sub9c234bede405_6 (ball_cons sub9c234bede405_7 (ball_cons sub9c234bede405_8 (ball_cons sub9c234bede405_9 (ball_nil))))))))))
def wordsExtra9c234bede405 := inputWords wiresExtra9c234bede405 494262109 223691845 pricesExtra9c234bede405
def rootsExtra9c234bede405 := initialStates wordsExtra9c234bede405 0xffffffffffffffffffffffff 0x820820820820820 0x8a28e38e28a38a4 10
theorem settingsExtra9c234bede405 : checkInputs wiresExtra9c234bede405 494262109 223691845 270570264 0xffffffffffffffffffffffff 0x820820820820820 0x8a28e38e28a38a4 10 pricesExtra9c234bede405 wordsExtra9c234bede405 = true := by decide +kernel
def child9c234bede405B := rootsExtra9c234bede405.flatMap (kidsLB 494262109 0xffffffffffffffffffffffff 0x820820820820820 9)
def child9c234bede405U := rootsExtra9c234bede405.flatMap (kidsLU 494262109 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
