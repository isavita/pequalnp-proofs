import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraa3d3451616c7 : List ℕ := [23, 94208, 266305, 532610, 6095888]
def pricesExtraa3d3451616c7 : List (ℕ × ℕ) := [(5768598, 7), (6124992, 8), (29127, 8), (5592405, 8), (91542, 8), (6030807, 8), (5858710, 8), (1864128, 8), (95703, 8), (1864135, 8)]
private theorem suba3d3451616c7_0 : localRefute wiresExtraa3d3451616c7 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_1 : localRefute wiresExtraa3d3451616c7 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_2 : localRefute wiresExtraa3d3451616c7 29127 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_3 : localRefute wiresExtraa3d3451616c7 5592405 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_4 : localRefute wiresExtraa3d3451616c7 91542 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_5 : localRefute wiresExtraa3d3451616c7 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_6 : localRefute wiresExtraa3d3451616c7 5858710 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_7 : localRefute wiresExtraa3d3451616c7 1864128 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_8 : localRefute wiresExtraa3d3451616c7 95703 7 1 := verifiedCut (by decide +kernel)
private theorem suba3d3451616c7_9 : localRefute wiresExtraa3d3451616c7 1864135 7 1 := verifiedCut (by decide +kernel)
theorem validExtraa3d3451616c7 : ∀ p ∈ pricesExtraa3d3451616c7, localRefute wiresExtraa3d3451616c7 p.1 (p.2-1) 1 := ball_cons suba3d3451616c7_0 (ball_cons suba3d3451616c7_1 (ball_cons suba3d3451616c7_2 (ball_cons suba3d3451616c7_3 (ball_cons suba3d3451616c7_4 (ball_cons suba3d3451616c7_5 (ball_cons suba3d3451616c7_6 (ball_cons suba3d3451616c7_7 (ball_cons suba3d3451616c7_8 (ball_cons suba3d3451616c7_9 (ball_nil))))))))))
def wordsExtraa3d3451616c7 := inputWords wiresExtraa3d3451616c7 6125015 5588165 pricesExtraa3d3451616c7
def rootsExtraa3d3451616c7 := initialStates wordsExtraa3d3451616c7 0xfffffffffffffff 0x820820820820820 0x861861861861862 9
theorem settingsExtraa3d3451616c7 : checkInputs wiresExtraa3d3451616c7 6125015 5588165 536850 0xfffffffffffffff 0x820820820820820 0x861861861861862 9 pricesExtraa3d3451616c7 wordsExtraa3d3451616c7 = true := by decide +kernel
def childa3d3451616c7B := rootsExtraa3d3451616c7.flatMap (kidsLB 6125015 0xfffffffffffffff 0x820820820820820 8)
def childa3d3451616c7U := rootsExtraa3d3451616c7.flatMap (kidsLU 6125015 0xfffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
