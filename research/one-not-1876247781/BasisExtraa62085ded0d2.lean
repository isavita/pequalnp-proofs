import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraa62085ded0d2 : List ℕ := [126976, 266305, 532610, 1065220, 2130463, 4260880, 8126464]
def pricesExtraa62085ded0d2 : List (ℕ × ℕ) := [(120669, 8), (7866270, 7), (3994575, 8), (29127, 7), (124830, 7), (1864128, 7), (5858710, 8), (7722845, 8), (6030807, 8), (7989150, 8)]
private theorem suba62085ded0d2_0 : localRefute wiresExtraa62085ded0d2 120669 7 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_1 : localRefute wiresExtraa62085ded0d2 7866270 6 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_2 : localRefute wiresExtraa62085ded0d2 3994575 7 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_3 : localRefute wiresExtraa62085ded0d2 29127 6 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_4 : localRefute wiresExtraa62085ded0d2 124830 6 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_5 : localRefute wiresExtraa62085ded0d2 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_6 : localRefute wiresExtraa62085ded0d2 5858710 7 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_7 : localRefute wiresExtraa62085ded0d2 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_8 : localRefute wiresExtraa62085ded0d2 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem suba62085ded0d2_9 : localRefute wiresExtraa62085ded0d2 7989150 7 1 := verifiedCut (by decide +kernel)
theorem validExtraa62085ded0d2 : ∀ p ∈ pricesExtraa62085ded0d2, localRefute wiresExtraa62085ded0d2 p.1 (p.2-1) 1 := ball_cons suba62085ded0d2_0 (ball_cons suba62085ded0d2_1 (ball_cons suba62085ded0d2_2 (ball_cons suba62085ded0d2_3 (ball_cons suba62085ded0d2_4 (ball_cons suba62085ded0d2_5 (ball_cons suba62085ded0d2_6 (ball_cons suba62085ded0d2_7 (ball_cons suba62085ded0d2_8 (ball_cons suba62085ded0d2_9 (ball_nil))))))))))
def wordsExtraa62085ded0d2 := inputWords wiresExtraa62085ded0d2 8255455 5588165 pricesExtraa62085ded0d2
def rootsExtraa62085ded0d2 := initialStates wordsExtraa62085ded0d2 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28e38e28e2 10
theorem settingsExtraa62085ded0d2 : checkInputs wiresExtraa62085ded0d2 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28e38e28e2 10 pricesExtraa62085ded0d2 wordsExtraa62085ded0d2 = true := by decide +kernel
def childa62085ded0d2B := rootsExtraa62085ded0d2.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childa62085ded0d2U := rootsExtraa62085ded0d2.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
