import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac340af3f6531 : List ℕ := [1344, 1365, 16644, 66576, 86016]
def pricesExtrac340af3f6531 : List (ℕ × ℕ) := [(1365, 5), (86037, 5), (70737, 5), (1300, 4), (69649, 4), (20800, 4), (20805, 4), (325, 2), (1105, 2), (87360, 5)]
private theorem subc340af3f6531_0 : localRefute wiresExtrac340af3f6531 1365 4 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_1 : localRefute wiresExtrac340af3f6531 86037 4 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_2 : localRefute wiresExtrac340af3f6531 70737 4 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_3 : localRefute wiresExtrac340af3f6531 1300 3 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_4 : localRefute wiresExtrac340af3f6531 69649 3 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_5 : localRefute wiresExtrac340af3f6531 20800 3 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_6 : localRefute wiresExtrac340af3f6531 20805 3 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_7 : localRefute wiresExtrac340af3f6531 325 1 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_8 : localRefute wiresExtrac340af3f6531 1105 1 1 := verifiedCut (by decide +kernel)
private theorem subc340af3f6531_9 : localRefute wiresExtrac340af3f6531 87360 4 1 := verifiedCut (by decide +kernel)
theorem validExtrac340af3f6531 : ∀ p ∈ pricesExtrac340af3f6531, localRefute wiresExtrac340af3f6531 p.1 (p.2-1) 1 := ball_cons subc340af3f6531_0 (ball_cons subc340af3f6531_1 (ball_cons subc340af3f6531_2 (ball_cons subc340af3f6531_3 (ball_cons subc340af3f6531_4 (ball_cons subc340af3f6531_5 (ball_cons subc340af3f6531_6 (ball_cons subc340af3f6531_7 (ball_cons subc340af3f6531_8 (ball_cons subc340af3f6531_9 (ball_nil))))))))))
def wordsExtrac340af3f6531 := inputWords wiresExtrac340af3f6531 87381 83013 pricesExtrac340af3f6531
def rootsExtrac340af3f6531 := initialStates wordsExtrac340af3f6531 0x3ffff 0x820820820820820 0x8a59638e38e28a2 7
theorem settingsExtrac340af3f6531 : checkInputs wiresExtrac340af3f6531 87381 83013 4368 0x3ffff 0x820820820820820 0x8a59638e38e28a2 7 pricesExtrac340af3f6531 wordsExtrac340af3f6531 = true := by decide +kernel
def childc340af3f6531B := rootsExtrac340af3f6531.flatMap (kidsLB 87381 0x3ffff 0x820820820820820 6)
def childc340af3f6531U := rootsExtrac340af3f6531.flatMap (kidsLU 87381 0x3ffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
