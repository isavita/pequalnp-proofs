import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraecdad189c2f2 : List ℕ := [58, 33562754, 134455816, 268502032, 973078528]
def pricesExtraecdad189c2f2 : List (ℕ × ℕ) := [(241338, 8), (838864050, 8), (973319808, 7), (939757112, 7), (208050, 7), (939527736, 7), (973082298, 8), (839068850, 8), (704817834, 6), (2730, 5)]
private theorem subecdad189c2f2_0 : localRefute wiresExtraecdad189c2f2 241338 7 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_1 : localRefute wiresExtraecdad189c2f2 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_2 : localRefute wiresExtraecdad189c2f2 973319808 6 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_3 : localRefute wiresExtraecdad189c2f2 939757112 6 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_4 : localRefute wiresExtraecdad189c2f2 208050 6 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_5 : localRefute wiresExtraecdad189c2f2 939527736 6 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_6 : localRefute wiresExtraecdad189c2f2 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_7 : localRefute wiresExtraecdad189c2f2 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_8 : localRefute wiresExtraecdad189c2f2 704817834 5 1 := verifiedCut (by decide +kernel)
private theorem subecdad189c2f2_9 : localRefute wiresExtraecdad189c2f2 2730 4 1 := verifiedCut (by decide +kernel)
theorem validExtraecdad189c2f2 : ∀ p ∈ pricesExtraecdad189c2f2, localRefute wiresExtraecdad189c2f2 p.1 (p.2-1) 1 := ball_cons subecdad189c2f2_0 (ball_cons subecdad189c2f2_1 (ball_cons subecdad189c2f2_2 (ball_cons subecdad189c2f2_3 (ball_cons subecdad189c2f2_4 (ball_cons subecdad189c2f2_5 (ball_cons subecdad189c2f2_6 (ball_cons subecdad189c2f2_7 (ball_cons subecdad189c2f2_8 (ball_cons subecdad189c2f2_9 (ball_nil))))))))))
def wordsExtraecdad189c2f2 := inputWords wiresExtraecdad189c2f2 973319866 704709792 pricesExtraecdad189c2f2
def rootsExtraecdad189c2f2 := initialStates wordsExtraecdad189c2f2 0x7fffffffffffffff 0x820820820820820 0x9238618a28a2861 9
theorem settingsExtraecdad189c2f2 : checkInputs wiresExtraecdad189c2f2 973319866 704709792 268610074 0x7fffffffffffffff 0x820820820820820 0x9238618a28a2861 9 pricesExtraecdad189c2f2 wordsExtraecdad189c2f2 = true := by decide +kernel
def childecdad189c2f2B := rootsExtraecdad189c2f2.flatMap (kidsLB 973319866 0x7fffffffffffffff 0x820820820820820 8)
def childecdad189c2f2U := rootsExtraecdad189c2f2.flatMap (kidsLU 973319866 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
