import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra94ad3a5bbde9 : List ℕ := [58, 3712, 237568, 15204352, 34087042, 136348168, 272696336, 818089008]
def pricesExtra94ad3a5bbde9 : List (ℕ × ℕ) := [(818088960, 6), (838864050, 7), (852172850, 8), (954207800, 8), (954433592, 8), (973319866, 9), (988286592, 8), (805309440, 4), (805502976, 4), (852176000, 8)]
private theorem sub94ad3a5bbde9_0 : localRefute wiresExtra94ad3a5bbde9 818088960 5 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_1 : localRefute wiresExtra94ad3a5bbde9 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_2 : localRefute wiresExtra94ad3a5bbde9 852172850 7 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_3 : localRefute wiresExtra94ad3a5bbde9 954207800 7 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_4 : localRefute wiresExtra94ad3a5bbde9 954433592 7 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_5 : localRefute wiresExtra94ad3a5bbde9 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_6 : localRefute wiresExtra94ad3a5bbde9 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_7 : localRefute wiresExtra94ad3a5bbde9 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_8 : localRefute wiresExtra94ad3a5bbde9 805502976 3 1 := verifiedCut (by decide +kernel)
private theorem sub94ad3a5bbde9_9 : localRefute wiresExtra94ad3a5bbde9 852176000 7 1 := verifiedCut (by decide +kernel)
theorem validExtra94ad3a5bbde9 : ∀ p ∈ pricesExtra94ad3a5bbde9, localRefute wiresExtra94ad3a5bbde9 p.1 (p.2-1) 1 := ball_cons sub94ad3a5bbde9_0 (ball_cons sub94ad3a5bbde9_1 (ball_cons sub94ad3a5bbde9_2 (ball_cons sub94ad3a5bbde9_3 (ball_cons sub94ad3a5bbde9_4 (ball_cons sub94ad3a5bbde9_5 (ball_cons sub94ad3a5bbde9_6 (ball_cons sub94ad3a5bbde9_7 (ball_cons sub94ad3a5bbde9_8 (ball_cons sub94ad3a5bbde9_9 (ball_nil))))))))))
def wordsExtra94ad3a5bbde9 := inputWords wiresExtra94ad3a5bbde9 988524218 717292704 pricesExtra94ad3a5bbde9
def rootsExtra94ad3a5bbde9 := initialStates wordsExtra94ad3a5bbde9 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a69a28628a28e4 10
theorem settingsExtra94ad3a5bbde9 : checkInputs wiresExtra94ad3a5bbde9 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a69a28628a28e4 10 pricesExtra94ad3a5bbde9 wordsExtra94ad3a5bbde9 = true := by decide +kernel
def child94ad3a5bbde9B := rootsExtra94ad3a5bbde9.flatMap (kidsLB 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child94ad3a5bbde9U := rootsExtra94ad3a5bbde9.flatMap (kidsLU 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
