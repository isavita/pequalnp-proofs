import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra8f611ff29baf : List ℕ := [208896, 13369344, 855638016, 1090785344, 2181570688, 17452565504, 34905131008, 54760833024]
def pricesExtra8f611ff29baf : List (ℕ × ℕ) := [(53435636800, 7), (579479680, 6), (52357499904, 6), (54526160000, 7), (37590141120, 6), (869010624, 7), (20719940800, 7), (54774414528, 8), (13110400, 5), (822086720, 5)]
private theorem sub8f611ff29baf_0 : localRefute wiresExtra8f611ff29baf 53435636800 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_1 : localRefute wiresExtra8f611ff29baf 579479680 5 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_2 : localRefute wiresExtra8f611ff29baf 52357499904 5 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_3 : localRefute wiresExtra8f611ff29baf 54526160000 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_4 : localRefute wiresExtra8f611ff29baf 37590141120 5 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_5 : localRefute wiresExtra8f611ff29baf 869010624 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_6 : localRefute wiresExtra8f611ff29baf 20719940800 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_7 : localRefute wiresExtra8f611ff29baf 54774414528 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_8 : localRefute wiresExtra8f611ff29baf 13110400 4 1 := verifiedCut (by decide +kernel)
private theorem sub8f611ff29baf_9 : localRefute wiresExtra8f611ff29baf 822086720 4 1 := verifiedCut (by decide +kernel)
theorem validExtra8f611ff29baf : ∀ p ∈ pricesExtra8f611ff29baf, localRefute wiresExtra8f611ff29baf p.1 (p.2-1) 1 := ball_cons sub8f611ff29baf_0 (ball_cons sub8f611ff29baf_1 (ball_cons sub8f611ff29baf_2 (ball_cons sub8f611ff29baf_3 (ball_cons sub8f611ff29baf_4 (ball_cons sub8f611ff29baf_5 (ball_cons sub8f611ff29baf_6 (ball_cons sub8f611ff29baf_7 (ball_cons sub8f611ff29baf_8 (ball_cons sub8f611ff29baf_9 (ball_nil))))))))))
def wordsExtra8f611ff29baf := inputWords wiresExtra8f611ff29baf 55630052544 1673856192 pricesExtra8f611ff29baf
def rootsExtra8f611ff29baf := initialStates wordsExtra8f611ff29baf 0x7ffffffffffffffffffffffff 0x820820820820820 0x9658a38e48e4923 10
theorem settingsExtra8f611ff29baf : checkInputs wiresExtra8f611ff29baf 55630052544 1673856192 53956196352 0x7ffffffffffffffffffffffff 0x820820820820820 0x9658a38e48e4923 10 pricesExtra8f611ff29baf wordsExtra8f611ff29baf = true := by decide +kernel
def child8f611ff29bafB := rootsExtra8f611ff29baf.flatMap (kidsLB 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child8f611ff29bafU := rootsExtra8f611ff29baf.flatMap (kidsLU 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
