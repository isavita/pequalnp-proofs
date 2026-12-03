import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad6bcc2a77ca9 : List ℕ := [1984, 126976, 17043520, 34087040, 68174080, 272696320, 520220672]
def pricesExtrad6bcc2a77ca9 : List (ℕ × ℕ) := [(409042944, 7), (477216768, 8), (426086400, 8), (511182720, 8), (494262080, 9), (306782208, 7), (443131520, 8), (238609280, 8), (511305600, 9), (443129856, 7)]
private theorem subd6bcc2a77ca9_0 : localRefute wiresExtrad6bcc2a77ca9 409042944 6 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_1 : localRefute wiresExtrad6bcc2a77ca9 477216768 7 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_2 : localRefute wiresExtrad6bcc2a77ca9 426086400 7 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_3 : localRefute wiresExtrad6bcc2a77ca9 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_4 : localRefute wiresExtrad6bcc2a77ca9 494262080 8 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_5 : localRefute wiresExtrad6bcc2a77ca9 306782208 6 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_6 : localRefute wiresExtrad6bcc2a77ca9 443131520 7 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_7 : localRefute wiresExtrad6bcc2a77ca9 238609280 7 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_8 : localRefute wiresExtrad6bcc2a77ca9 511305600 8 1 := verifiedCut (by decide +kernel)
private theorem subd6bcc2a77ca9_9 : localRefute wiresExtrad6bcc2a77ca9 443129856 6 1 := verifiedCut (by decide +kernel)
theorem validExtrad6bcc2a77ca9 : ∀ p ∈ pricesExtrad6bcc2a77ca9, localRefute wiresExtrad6bcc2a77ca9 p.1 (p.2-1) 1 := ball_cons subd6bcc2a77ca9_0 (ball_cons subd6bcc2a77ca9_1 (ball_cons subd6bcc2a77ca9_2 (ball_cons subd6bcc2a77ca9_3 (ball_cons subd6bcc2a77ca9_4 (ball_cons subd6bcc2a77ca9_5 (ball_cons subd6bcc2a77ca9_6 (ball_cons subd6bcc2a77ca9_7 (ball_cons subd6bcc2a77ca9_8 (ball_cons subd6bcc2a77ca9_9 (ball_nil))))))))))
def wordsExtrad6bcc2a77ca9 := inputWords wiresExtrad6bcc2a77ca9 528349120 257246400 pricesExtrad6bcc2a77ca9
def rootsExtrad6bcc2a77ca9 := initialStates wordsExtrad6bcc2a77ca9 0xffffffffffffffffffffffff 0x820820820820820 0x8e18a28e18a28a3 10
theorem settingsExtrad6bcc2a77ca9 : checkInputs wiresExtrad6bcc2a77ca9 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 0x8e18a28e18a28a3 10 pricesExtrad6bcc2a77ca9 wordsExtrad6bcc2a77ca9 = true := by decide +kernel
def childd6bcc2a77ca9B := rootsExtrad6bcc2a77ca9.flatMap (kidsLB 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
def childd6bcc2a77ca9U := rootsExtrad6bcc2a77ca9.flatMap (kidsLU 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
