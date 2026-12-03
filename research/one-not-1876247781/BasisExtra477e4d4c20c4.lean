import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra477e4d4c20c4 : List ℕ := [62, 3968, 253952, 532610, 1065220, 4260880, 8521760]
def pricesExtra477e4d4c20c4 : List (ℕ × ℕ) := [(7866270, 8), (15208122, 8), (16510848, 8), (14909496, 6), (15978300, 8), (15445690, 8), (15732540, 7), (12249984, 7), (7341852, 6), (14683704, 6)]
private theorem sub477e4d4c20c4_0 : localRefute wiresExtra477e4d4c20c4 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_1 : localRefute wiresExtra477e4d4c20c4 15208122 7 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_2 : localRefute wiresExtra477e4d4c20c4 16510848 7 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_3 : localRefute wiresExtra477e4d4c20c4 14909496 5 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_4 : localRefute wiresExtra477e4d4c20c4 15978300 7 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_5 : localRefute wiresExtra477e4d4c20c4 15445690 7 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_6 : localRefute wiresExtra477e4d4c20c4 15732540 6 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_7 : localRefute wiresExtra477e4d4c20c4 12249984 6 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_8 : localRefute wiresExtra477e4d4c20c4 7341852 5 1 := verifiedCut (by decide +kernel)
private theorem sub477e4d4c20c4_9 : localRefute wiresExtra477e4d4c20c4 14683704 5 1 := verifiedCut (by decide +kernel)
theorem validExtra477e4d4c20c4 : ∀ p ∈ pricesExtra477e4d4c20c4, localRefute wiresExtra477e4d4c20c4 p.1 (p.2-1) 1 := ball_cons sub477e4d4c20c4_0 (ball_cons sub477e4d4c20c4_1 (ball_cons sub477e4d4c20c4_2 (ball_cons sub477e4d4c20c4_3 (ball_cons sub477e4d4c20c4_4 (ball_cons sub477e4d4c20c4_5 (ball_cons sub477e4d4c20c4_6 (ball_cons sub477e4d4c20c4_7 (ball_cons sub477e4d4c20c4_8 (ball_cons sub477e4d4c20c4_9 (ball_nil))))))))))
def wordsExtra477e4d4c20c4 := inputWords wiresExtra477e4d4c20c4 16510910 13714596 pricesExtra477e4d4c20c4
def rootsExtra477e4d4c20c4 := initialStates wordsExtra477e4d4c20c4 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248e38a29228a2 10
theorem settingsExtra477e4d4c20c4 : checkInputs wiresExtra477e4d4c20c4 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248e38a29228a2 10 pricesExtra477e4d4c20c4 wordsExtra477e4d4c20c4 = true := by decide +kernel
def child477e4d4c20c4B := rootsExtra477e4d4c20c4.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child477e4d4c20c4U := rootsExtra477e4d4c20c4.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
