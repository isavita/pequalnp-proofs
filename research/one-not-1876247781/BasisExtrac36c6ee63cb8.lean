import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac36c6ee63cb8 : List ℕ := [3264, 208896, 13369344, 1074008129, 17184130064, 54761365634]
def pricesExtrac36c6ee63cb8 : List (ℕ × ℕ) := [(53687299250, 8), (54761045235, 9), (208050, 8), (54774205683, 8), (54774411315, 8), (13048945, 8), (13110450, 7), (54761041971, 7), (37581109475, 7), (52613553265, 8)]
private theorem subc36c6ee63cb8_0 : localRefute wiresExtrac36c6ee63cb8 53687299250 7 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_1 : localRefute wiresExtrac36c6ee63cb8 54761045235 8 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_2 : localRefute wiresExtrac36c6ee63cb8 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_3 : localRefute wiresExtrac36c6ee63cb8 54774205683 7 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_4 : localRefute wiresExtrac36c6ee63cb8 54774411315 7 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_5 : localRefute wiresExtrac36c6ee63cb8 13048945 7 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_6 : localRefute wiresExtrac36c6ee63cb8 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_7 : localRefute wiresExtrac36c6ee63cb8 54761041971 6 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_8 : localRefute wiresExtrac36c6ee63cb8 37581109475 6 1 := verifiedCut (by decide +kernel)
private theorem subc36c6ee63cb8_9 : localRefute wiresExtrac36c6ee63cb8 52613553265 7 1 := verifiedCut (by decide +kernel)
theorem validExtrac36c6ee63cb8 : ∀ p ∈ pricesExtrac36c6ee63cb8, localRefute wiresExtrac36c6ee63cb8 p.1 (p.2-1) 1 := ball_cons subc36c6ee63cb8_0 (ball_cons subc36c6ee63cb8_1 (ball_cons subc36c6ee63cb8_2 (ball_cons subc36c6ee63cb8_3 (ball_cons subc36c6ee63cb8_4 (ball_cons subc36c6ee63cb8_5 (ball_cons subc36c6ee63cb8_6 (ball_cons subc36c6ee63cb8_7 (ball_cons subc36c6ee63cb8_8 (ball_cons subc36c6ee63cb8_9 (ball_nil))))))))))
def wordsExtrac36c6ee63cb8 := inputWords wiresExtrac36c6ee63cb8 54774414579 1086653665 pricesExtrac36c6ee63cb8
def rootsExtrac36c6ee63cb8 := initialStates wordsExtrac36c6ee63cb8 0xfffffffffffffffffffffffff 0x820820820820820 0x8a38e38a28a2862 10
theorem settingsExtrac36c6ee63cb8 : checkInputs wiresExtrac36c6ee63cb8 54774414579 1086653665 53687760914 0xfffffffffffffffffffffffff 0x820820820820820 0x8a38e38a28a2862 10 pricesExtrac36c6ee63cb8 wordsExtrac36c6ee63cb8 = true := by decide +kernel
def childc36c6ee63cb8B := rootsExtrac36c6ee63cb8.flatMap (kidsLB 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childc36c6ee63cb8U := rootsExtrac36c6ee63cb8.flatMap (kidsLU 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
