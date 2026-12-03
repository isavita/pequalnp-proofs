import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra63ad3c306535 : List ℕ := [3712, 237568, 15204352, 34087042, 136348168, 272696336, 272699024, 973078528]
def pricesExtra63ad3c306535 : List (ℕ × ℕ) := [(208050, 7), (851971250, 8), (973082298, 8), (15208122, 8), (988286650, 9), (838864050, 7), (13110450, 7), (973319866, 9), (839068850, 8), (13315250, 8)]
private theorem sub63ad3c306535_0 : localRefute wiresExtra63ad3c306535 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_1 : localRefute wiresExtra63ad3c306535 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_2 : localRefute wiresExtra63ad3c306535 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_3 : localRefute wiresExtra63ad3c306535 15208122 7 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_4 : localRefute wiresExtra63ad3c306535 988286650 8 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_5 : localRefute wiresExtra63ad3c306535 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_6 : localRefute wiresExtra63ad3c306535 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_7 : localRefute wiresExtra63ad3c306535 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_8 : localRefute wiresExtra63ad3c306535 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub63ad3c306535_9 : localRefute wiresExtra63ad3c306535 13315250 7 1 := verifiedCut (by decide +kernel)
theorem validExtra63ad3c306535 : ∀ p ∈ pricesExtra63ad3c306535, localRefute wiresExtra63ad3c306535 p.1 (p.2-1) 1 := ball_cons sub63ad3c306535_0 (ball_cons sub63ad3c306535_1 (ball_cons sub63ad3c306535_2 (ball_cons sub63ad3c306535_3 (ball_cons sub63ad3c306535_4 (ball_cons sub63ad3c306535_5 (ball_cons sub63ad3c306535_6 (ball_cons sub63ad3c306535_7 (ball_cons sub63ad3c306535_8 (ball_cons sub63ad3c306535_9 (ball_nil))))))))))
def wordsExtra63ad3c306535 := inputWords wiresExtra63ad3c306535 988524218 717292704 pricesExtra63ad3c306535
def rootsExtra63ad3c306535 := initialStates wordsExtra63ad3c306535 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28638e18a28a3 10
theorem settingsExtra63ad3c306535 : checkInputs wiresExtra63ad3c306535 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28638e18a28a3 10 pricesExtra63ad3c306535 wordsExtra63ad3c306535 = true := by decide +kernel
def child63ad3c306535B := rootsExtra63ad3c306535.flatMap (kidsLB 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child63ad3c306535U := rootsExtra63ad3c306535.flatMap (kidsLU 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
