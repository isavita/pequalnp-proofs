import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra67a85c9411e2 : List ℕ := [3392, 217088, 1073745985, 4294987076, 17179935760, 56908316672]
def pricesExtra67a85c9411e2 : List (ℕ × ℕ) := [(216372, 7), (220533, 8), (55834791220, 8), (52613550129, 6), (39728599077, 6), (22548665685, 8), (196656, 4), (56908533813, 7), (55834787892, 6), (203889, 7)]
private theorem sub67a85c9411e2_0 : localRefute wiresExtra67a85c9411e2 216372 6 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_1 : localRefute wiresExtra67a85c9411e2 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_2 : localRefute wiresExtra67a85c9411e2 55834791220 7 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_3 : localRefute wiresExtra67a85c9411e2 52613550129 5 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_4 : localRefute wiresExtra67a85c9411e2 39728599077 5 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_5 : localRefute wiresExtra67a85c9411e2 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_6 : localRefute wiresExtra67a85c9411e2 196656 3 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_7 : localRefute wiresExtra67a85c9411e2 56908533813 6 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_8 : localRefute wiresExtra67a85c9411e2 55834787892 5 1 := verifiedCut (by decide +kernel)
private theorem sub67a85c9411e2_9 : localRefute wiresExtra67a85c9411e2 203889 6 1 := verifiedCut (by decide +kernel)
theorem validExtra67a85c9411e2 : ∀ p ∈ pricesExtra67a85c9411e2, localRefute wiresExtra67a85c9411e2 p.1 (p.2-1) 1 := ball_cons sub67a85c9411e2_0 (ball_cons sub67a85c9411e2_1 (ball_cons sub67a85c9411e2_2 (ball_cons sub67a85c9411e2_3 (ball_cons sub67a85c9411e2_4 (ball_cons sub67a85c9411e2_5 (ball_cons sub67a85c9411e2_6 (ball_cons sub67a85c9411e2_7 (ball_cons sub67a85c9411e2_8 (ball_cons sub67a85c9411e2_9 (ball_nil))))))))))
def wordsExtra67a85c9411e2 := inputWords wiresExtra67a85c9411e2 56908537205 1073824869 pricesExtra67a85c9411e2
def rootsExtra67a85c9411e2 := initialStates wordsExtra67a85c9411e2 0xffffffffffffffff 0x820820820820820 0x8a38a58638e1862 9
theorem settingsExtra67a85c9411e2 : checkInputs wiresExtra67a85c9411e2 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 0x8a38a58638e1862 9 pricesExtra67a85c9411e2 wordsExtra67a85c9411e2 = true := by decide +kernel
def child67a85c9411e2B := rootsExtra67a85c9411e2.flatMap (kidsLB 56908537205 0xffffffffffffffff 0x820820820820820 8)
def child67a85c9411e2U := rootsExtra67a85c9411e2.flatMap (kidsLU 56908537205 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
