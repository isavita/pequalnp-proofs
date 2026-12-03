import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra289e5fa1d0b5 : List ℕ := [55, 3520, 532610, 1065220, 4260880, 8615968, 14417920]
def pricesExtra289e5fa1d0b5 : List (ℕ × ℕ) := [(220533, 8), (10385856, 7), (13581555, 8), (162279, 7), (212211, 7), (14114165, 8), (13048945, 7), (10385895, 8), (203889, 6), (228855, 8)]
private theorem sub289e5fa1d0b5_0 : localRefute wiresExtra289e5fa1d0b5 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_1 : localRefute wiresExtra289e5fa1d0b5 10385856 6 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_2 : localRefute wiresExtra289e5fa1d0b5 13581555 7 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_3 : localRefute wiresExtra289e5fa1d0b5 162279 6 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_4 : localRefute wiresExtra289e5fa1d0b5 212211 6 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_5 : localRefute wiresExtra289e5fa1d0b5 14114165 7 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_6 : localRefute wiresExtra289e5fa1d0b5 13048945 6 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_7 : localRefute wiresExtra289e5fa1d0b5 10385895 7 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_8 : localRefute wiresExtra289e5fa1d0b5 203889 5 1 := verifiedCut (by decide +kernel)
private theorem sub289e5fa1d0b5_9 : localRefute wiresExtra289e5fa1d0b5 228855 7 1 := verifiedCut (by decide +kernel)
theorem validExtra289e5fa1d0b5 : ∀ p ∈ pricesExtra289e5fa1d0b5, localRefute wiresExtra289e5fa1d0b5 p.1 (p.2-1) 1 := ball_cons sub289e5fa1d0b5_0 (ball_cons sub289e5fa1d0b5_1 (ball_cons sub289e5fa1d0b5_2 (ball_cons sub289e5fa1d0b5_3 (ball_cons sub289e5fa1d0b5_4 (ball_cons sub289e5fa1d0b5_5 (ball_cons sub289e5fa1d0b5_6 (ball_cons sub289e5fa1d0b5_7 (ball_cons sub289e5fa1d0b5_8 (ball_cons sub289e5fa1d0b5_9 (ball_nil))))))))))
def wordsExtra289e5fa1d0b5 := inputWords wiresExtra289e5fa1d0b5 14646775 13976805 pricesExtra289e5fa1d0b5
def rootsExtra289e5fa1d0b5 := initialStates wordsExtra289e5fa1d0b5 0xffffffffffffffffffffffff 0x820820820820820 0x8a48a38a38e28e2 10
theorem settingsExtra289e5fa1d0b5 : checkInputs wiresExtra289e5fa1d0b5 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 0x8a48a38a38e28e2 10 pricesExtra289e5fa1d0b5 wordsExtra289e5fa1d0b5 = true := by decide +kernel
def child289e5fa1d0b5B := rootsExtra289e5fa1d0b5.flatMap (kidsLB 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
def child289e5fa1d0b5U := rootsExtra289e5fa1d0b5.flatMap (kidsLU 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
