import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraebc3ced155dd : List ℕ := [3008, 12320768, 788529152, 1090785344, 4363141376, 8726282752, 34905131008, 50465865728]
def pricesExtraebc3ced155dd : List (ℕ × ℕ) := [(10119552, 7), (7516221888, 7), (41886316992, 9), (664697280, 9), (16110121920, 9), (16357848000, 9), (42530404800, 9), (784001920, 9), (12516288, 9), (7635497408, 9)]
private theorem subebc3ced155dd_0 : localRefute wiresExtraebc3ced155dd 10119552 6 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_1 : localRefute wiresExtraebc3ced155dd 7516221888 6 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_2 : localRefute wiresExtraebc3ced155dd 41886316992 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_3 : localRefute wiresExtraebc3ced155dd 664697280 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_4 : localRefute wiresExtraebc3ced155dd 16110121920 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_5 : localRefute wiresExtraebc3ced155dd 16357848000 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_6 : localRefute wiresExtraebc3ced155dd 42530404800 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_7 : localRefute wiresExtraebc3ced155dd 784001920 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_8 : localRefute wiresExtraebc3ced155dd 12516288 8 1 := verifiedCut (by decide +kernel)
private theorem subebc3ced155dd_9 : localRefute wiresExtraebc3ced155dd 7635497408 8 1 := verifiedCut (by decide +kernel)
theorem validExtraebc3ced155dd : ∀ p ∈ pricesExtraebc3ced155dd, localRefute wiresExtraebc3ced155dd p.1 (p.2-1) 1 := ball_cons subebc3ced155dd_0 (ball_cons subebc3ced155dd_1 (ball_cons subebc3ced155dd_2 (ball_cons subebc3ced155dd_3 (ball_cons subebc3ced155dd_4 (ball_cons subebc3ced155dd_5 (ball_cons subebc3ced155dd_6 (ball_cons subebc3ced155dd_7 (ball_cons subebc3ced155dd_8 (ball_cons subebc3ced155dd_9 (ball_nil))))))))))
def wordsExtraebc3ced155dd := inputWords wiresExtraebc3ced155dd 51266911168 1871986880 pricesExtraebc3ced155dd
def rootsExtraebc3ced155dd := initialStates wordsExtraebc3ced155dd 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a2924 11
theorem settingsExtraebc3ced155dd : checkInputs wiresExtraebc3ced155dd 51266911168 1871986880 49394924288 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a2924 11 pricesExtraebc3ced155dd wordsExtraebc3ced155dd = true := by decide +kernel
def childebc3ced155ddB := rootsExtraebc3ced155dd.flatMap (kidsLB 51266911168 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def childebc3ced155ddU := rootsExtraebc3ced155dd.flatMap (kidsLU 51266911168 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
end PEqualNP.Outside.V_meta_124687__k15
