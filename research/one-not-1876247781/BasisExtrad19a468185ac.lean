import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad19a468185ac : List ℕ := [29, 118784, 1073745985, 8589969224, 17179935760]
def pricesExtrad19a468185ac : List (ℕ × ℕ) := [(31138633536, 7), (13958697805, 7), (30064887580, 7), (22548665685, 8), (5368729600, 4), (31138514781, 6), (31138631709, 7), (120669, 7), (13958697792, 5), (30064772892, 5)]
private theorem subd19a468185ac_0 : localRefute wiresExtrad19a468185ac 31138633536 6 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_1 : localRefute wiresExtrad19a468185ac 13958697805 6 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_2 : localRefute wiresExtrad19a468185ac 30064887580 6 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_3 : localRefute wiresExtrad19a468185ac 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_4 : localRefute wiresExtrad19a468185ac 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_5 : localRefute wiresExtrad19a468185ac 31138514781 5 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_6 : localRefute wiresExtrad19a468185ac 31138631709 6 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_7 : localRefute wiresExtrad19a468185ac 120669 6 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_8 : localRefute wiresExtrad19a468185ac 13958697792 4 1 := verifiedCut (by decide +kernel)
private theorem subd19a468185ac_9 : localRefute wiresExtrad19a468185ac 30064772892 4 1 := verifiedCut (by decide +kernel)
theorem validExtrad19a468185ac : ∀ p ∈ pricesExtrad19a468185ac, localRefute wiresExtrad19a468185ac p.1 (p.2-1) 1 := ball_cons subd19a468185ac_0 (ball_cons subd19a468185ac_1 (ball_cons subd19a468185ac_2 (ball_cons subd19a468185ac_3 (ball_cons subd19a468185ac_4 (ball_cons subd19a468185ac_5 (ball_cons subd19a468185ac_6 (ball_cons subd19a468185ac_7 (ball_cons subd19a468185ac_8 (ball_cons subd19a468185ac_9 (ball_nil))))))))))
def wordsExtrad19a468185ac := inputWords wiresExtrad19a468185ac 31138633565 1073824837 pricesExtrad19a468185ac
def rootsExtrad19a468185ac := initialStates wordsExtrad19a468185ac 0x7fffffffffffffff 0x820820820820820 0x9248a28e58628a2 9
theorem settingsExtrad19a468185ac : checkInputs wiresExtrad19a468185ac 31138633565 1073824837 30064808728 0x7fffffffffffffff 0x820820820820820 0x9248a28e58628a2 9 pricesExtrad19a468185ac wordsExtrad19a468185ac = true := by decide +kernel
def childd19a468185acB := rootsExtrad19a468185ac.flatMap (kidsLB 31138633565 0x7fffffffffffffff 0x820820820820820 8)
def childd19a468185acU := rootsExtrad19a468185ac.flatMap (kidsLU 31138633565 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
