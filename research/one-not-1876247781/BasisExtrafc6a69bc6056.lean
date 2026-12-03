import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrafc6a69bc6056 : List ℕ := [3968, 16252928, 34078850, 136315400, 272630800, 1041236228]
def pricesExtrafc6a69bc6056 : List (ℕ × ℕ) := [(905973174, 7), (13110450, 7), (1022365500, 8), (988286650, 9), (771754926, 7), (1006636860, 7), (920128950, 8), (973082298, 8), (838864050, 7), (1040191422, 8)]
private theorem subfc6a69bc6056_0 : localRefute wiresExtrafc6a69bc6056 905973174 6 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_1 : localRefute wiresExtrafc6a69bc6056 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_2 : localRefute wiresExtrafc6a69bc6056 1022365500 7 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_3 : localRefute wiresExtrafc6a69bc6056 988286650 8 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_4 : localRefute wiresExtrafc6a69bc6056 771754926 6 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_5 : localRefute wiresExtrafc6a69bc6056 1006636860 6 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_6 : localRefute wiresExtrafc6a69bc6056 920128950 7 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_7 : localRefute wiresExtrafc6a69bc6056 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_8 : localRefute wiresExtrafc6a69bc6056 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subfc6a69bc6056_9 : localRefute wiresExtrafc6a69bc6056 1040191422 7 1 := verifiedCut (by decide +kernel)
theorem validExtrafc6a69bc6056 : ∀ p ∈ pricesExtrafc6a69bc6056, localRefute wiresExtrafc6a69bc6056 p.1 (p.2-1) 1 := ball_cons subfc6a69bc6056_0 (ball_cons subfc6a69bc6056_1 (ball_cons subfc6a69bc6056_2 (ball_cons subfc6a69bc6056_3 (ball_cons subfc6a69bc6056_4 (ball_cons subfc6a69bc6056_5 (ball_cons subfc6a69bc6056_6 (ball_cons subfc6a69bc6056_7 (ball_cons subfc6a69bc6056_8 (ball_cons subfc6a69bc6056_9 (ball_nil))))))))))
def wordsExtrafc6a69bc6056 := inputWords wiresExtrafc6a69bc6056 1056444350 785384612 pricesExtrafc6a69bc6056
def rootsExtrafc6a69bc6056 := initialStates wordsExtrafc6a69bc6056 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28e38628e3 10
theorem settingsExtrafc6a69bc6056 : checkInputs wiresExtrafc6a69bc6056 1056444350 785384612 271059738 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28e38628e3 10 pricesExtrafc6a69bc6056 wordsExtrafc6a69bc6056 = true := by decide +kernel
def childfc6a69bc6056B := rootsExtrafc6a69bc6056.flatMap (kidsLB 1056444350 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childfc6a69bc6056U := rootsExtrafc6a69bc6056.flatMap (kidsLU 1056444350 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
