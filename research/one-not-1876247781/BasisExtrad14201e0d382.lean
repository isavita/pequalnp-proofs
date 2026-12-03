import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad14201e0d382 : List ℕ := [54, 3456, 16644, 66576, 133152]
def pricesExtrad14201e0d382 : List (ℕ × ℕ) := [(158118, 7), (91520, 5), (208050, 6), (91542, 6), (158080, 5), (224640, 6), (24960, 4), (213044, 5), (2210, 4), (390, 4)]
private theorem subd14201e0d382_0 : localRefute wiresExtrad14201e0d382 158118 6 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_1 : localRefute wiresExtrad14201e0d382 91520 4 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_2 : localRefute wiresExtrad14201e0d382 208050 5 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_3 : localRefute wiresExtrad14201e0d382 91542 5 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_4 : localRefute wiresExtrad14201e0d382 158080 4 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_5 : localRefute wiresExtrad14201e0d382 224640 5 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_6 : localRefute wiresExtrad14201e0d382 24960 3 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_7 : localRefute wiresExtrad14201e0d382 213044 4 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_8 : localRefute wiresExtrad14201e0d382 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subd14201e0d382_9 : localRefute wiresExtrad14201e0d382 390 3 1 := verifiedCut (by decide +kernel)
theorem validExtrad14201e0d382 : ∀ p ∈ pricesExtrad14201e0d382, localRefute wiresExtrad14201e0d382 p.1 (p.2-1) 1 := ball_cons subd14201e0d382_0 (ball_cons subd14201e0d382_1 (ball_cons subd14201e0d382_2 (ball_cons subd14201e0d382_3 (ball_cons subd14201e0d382_4 (ball_cons subd14201e0d382_5 (ball_cons subd14201e0d382_6 (ball_cons subd14201e0d382_7 (ball_cons subd14201e0d382_8 (ball_cons subd14201e0d382_9 (ball_nil))))))))))
def wordsExtrad14201e0d382 := inputWords wiresExtrad14201e0d382 224694 83108 pricesExtrad14201e0d382
def rootsExtrad14201e0d382 := initialStates wordsExtrad14201e0d382 0xfffffffff 0x820820820820820 0x9248e48a38a28e1 8
theorem settingsExtrad14201e0d382 : checkInputs wiresExtrad14201e0d382 224694 83108 141586 0xfffffffff 0x820820820820820 0x9248e48a38a28e1 8 pricesExtrad14201e0d382 wordsExtrad14201e0d382 = true := by decide +kernel
def childd14201e0d382B := rootsExtrad14201e0d382.flatMap (kidsLB 224694 0xfffffffff 0x820820820820820 7)
def childd14201e0d382U := rootsExtrad14201e0d382.flatMap (kidsLU 224694 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
