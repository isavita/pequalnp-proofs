import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra6054bbb2fd6c : List ℕ := [3712, 237568, 15204352, 34087042, 136348168, 272696336, 973082240]
def pricesExtra6054bbb2fd6c : List (ℕ × ℕ) := [(671091240, 7), (939527736, 8), (851971250, 8), (973319866, 9), (208050, 8), (954437176, 9), (988286650, 9), (973082298, 8), (838864050, 7), (704645802, 7)]
private theorem sub6054bbb2fd6c_0 : localRefute wiresExtra6054bbb2fd6c 671091240 6 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_1 : localRefute wiresExtra6054bbb2fd6c 939527736 7 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_2 : localRefute wiresExtra6054bbb2fd6c 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_3 : localRefute wiresExtra6054bbb2fd6c 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_4 : localRefute wiresExtra6054bbb2fd6c 208050 7 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_5 : localRefute wiresExtra6054bbb2fd6c 954437176 8 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_6 : localRefute wiresExtra6054bbb2fd6c 988286650 8 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_7 : localRefute wiresExtra6054bbb2fd6c 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_8 : localRefute wiresExtra6054bbb2fd6c 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem sub6054bbb2fd6c_9 : localRefute wiresExtra6054bbb2fd6c 704645802 6 1 := verifiedCut (by decide +kernel)
theorem validExtra6054bbb2fd6c : ∀ p ∈ pricesExtra6054bbb2fd6c, localRefute wiresExtra6054bbb2fd6c p.1 (p.2-1) 1 := ball_cons sub6054bbb2fd6c_0 (ball_cons sub6054bbb2fd6c_1 (ball_cons sub6054bbb2fd6c_2 (ball_cons sub6054bbb2fd6c_3 (ball_cons sub6054bbb2fd6c_4 (ball_cons sub6054bbb2fd6c_5 (ball_cons sub6054bbb2fd6c_6 (ball_cons sub6054bbb2fd6c_7 (ball_cons sub6054bbb2fd6c_8 (ball_cons sub6054bbb2fd6c_9 (ball_nil))))))))))
def wordsExtra6054bbb2fd6c := inputWords wiresExtra6054bbb2fd6c 988524218 717292704 pricesExtra6054bbb2fd6c
def rootsExtra6054bbb2fd6c := initialStates wordsExtra6054bbb2fd6c 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a18628628a3 10
theorem settingsExtra6054bbb2fd6c : checkInputs wiresExtra6054bbb2fd6c 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a18628628a3 10 pricesExtra6054bbb2fd6c wordsExtra6054bbb2fd6c = true := by decide +kernel
def child6054bbb2fd6cB := rootsExtra6054bbb2fd6c.flatMap (kidsLB 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child6054bbb2fd6cU := rootsExtra6054bbb2fd6c.flatMap (kidsLU 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
