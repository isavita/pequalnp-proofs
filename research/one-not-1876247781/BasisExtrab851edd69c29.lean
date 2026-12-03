import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab851edd69c29 : List ℕ := [3968, 253952, 532670, 1065220, 4260880, 8521760]
def pricesExtrab851edd69c29 : List (ℕ × ℕ) := [(7866270, 8), (15208122, 8), (15445690, 8), (16256958, 8), (12250030, 7), (16510848, 8), (14909496, 6), (14380470, 8), (15978300, 8), (16506942, 7)]
private theorem subb851edd69c29_0 : localRefute wiresExtrab851edd69c29 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_1 : localRefute wiresExtrab851edd69c29 15208122 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_2 : localRefute wiresExtrab851edd69c29 15445690 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_3 : localRefute wiresExtrab851edd69c29 16256958 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_4 : localRefute wiresExtrab851edd69c29 12250030 6 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_5 : localRefute wiresExtrab851edd69c29 16510848 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_6 : localRefute wiresExtrab851edd69c29 14909496 5 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_7 : localRefute wiresExtrab851edd69c29 14380470 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_8 : localRefute wiresExtrab851edd69c29 15978300 7 1 := verifiedCut (by decide +kernel)
private theorem subb851edd69c29_9 : localRefute wiresExtrab851edd69c29 16506942 6 1 := verifiedCut (by decide +kernel)
theorem validExtrab851edd69c29 : ∀ p ∈ pricesExtrab851edd69c29, localRefute wiresExtrab851edd69c29 p.1 (p.2-1) 1 := ball_cons subb851edd69c29_0 (ball_cons subb851edd69c29_1 (ball_cons subb851edd69c29_2 (ball_cons subb851edd69c29_3 (ball_cons subb851edd69c29_4 (ball_cons subb851edd69c29_5 (ball_cons subb851edd69c29_6 (ball_cons subb851edd69c29_7 (ball_cons subb851edd69c29_8 (ball_cons subb851edd69c29_9 (ball_nil))))))))))
def wordsExtrab851edd69c29 := inputWords wiresExtrab851edd69c29 16510910 13714596 pricesExtrab851edd69c29
def rootsExtrab851edd69c29 := initialStates wordsExtrab851edd69c29 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a48a38a28a2 10
theorem settingsExtrab851edd69c29 : checkInputs wiresExtrab851edd69c29 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a48a38a28a2 10 pricesExtrab851edd69c29 wordsExtrab851edd69c29 = true := by decide +kernel
def childb851edd69c29B := rootsExtrab851edd69c29.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childb851edd69c29U := rootsExtrab851edd69c29.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
