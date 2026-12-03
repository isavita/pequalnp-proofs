import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac182c39596cf : List ℕ := [1344, 16644, 66576, 66581, 86016]
def pricesExtrac182c39596cf : List (ℕ × ℕ) := [(20800, 4), (1365, 5), (20805, 5), (69649, 3), (70737, 4), (86037, 4), (87360, 5), (325, 2), (1105, 2), (83220, 3)]
private theorem subc182c39596cf_0 : localRefute wiresExtrac182c39596cf 20800 3 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_1 : localRefute wiresExtrac182c39596cf 1365 4 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_2 : localRefute wiresExtrac182c39596cf 20805 4 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_3 : localRefute wiresExtrac182c39596cf 69649 2 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_4 : localRefute wiresExtrac182c39596cf 70737 3 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_5 : localRefute wiresExtrac182c39596cf 86037 3 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_6 : localRefute wiresExtrac182c39596cf 87360 4 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_7 : localRefute wiresExtrac182c39596cf 325 1 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_8 : localRefute wiresExtrac182c39596cf 1105 1 1 := verifiedCut (by decide +kernel)
private theorem subc182c39596cf_9 : localRefute wiresExtrac182c39596cf 83220 2 1 := verifiedCut (by decide +kernel)
theorem validExtrac182c39596cf : ∀ p ∈ pricesExtrac182c39596cf, localRefute wiresExtrac182c39596cf p.1 (p.2-1) 1 := ball_cons subc182c39596cf_0 (ball_cons subc182c39596cf_1 (ball_cons subc182c39596cf_2 (ball_cons subc182c39596cf_3 (ball_cons subc182c39596cf_4 (ball_cons subc182c39596cf_5 (ball_cons subc182c39596cf_6 (ball_cons subc182c39596cf_7 (ball_cons subc182c39596cf_8 (ball_cons subc182c39596cf_9 (ball_nil))))))))))
def wordsExtrac182c39596cf := inputWords wiresExtrac182c39596cf 87381 83013 pricesExtrac182c39596cf
def rootsExtrac182c39596cf := initialStates wordsExtrac182c39596cf 0x3ffff 0x820820820820820 0x9259628e39228a3 7
theorem settingsExtrac182c39596cf : checkInputs wiresExtrac182c39596cf 87381 83013 4368 0x3ffff 0x820820820820820 0x9259628e39228a3 7 pricesExtrac182c39596cf wordsExtrac182c39596cf = true := by decide +kernel
def childc182c39596cfB := rootsExtrac182c39596cf.flatMap (kidsLB 87381 0x3ffff 0x820820820820820 6)
def childc182c39596cfU := rootsExtrac182c39596cf.flatMap (kidsLU 87381 0x3ffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
