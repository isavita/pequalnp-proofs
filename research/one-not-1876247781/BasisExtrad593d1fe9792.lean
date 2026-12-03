import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad593d1fe9792 : List ℕ := [55, 225280, 266305, 1065220, 4260880, 4793490, 8521760, 14417920]
def pricesExtrad593d1fe9792 : List (ℕ × ℕ) := [(91542, 7), (13110450, 7), (1864128, 7), (14380416, 8), (5768598, 7), (29127, 7), (158118, 7), (6125015, 9), (10119552, 7), (13315250, 8)]
private theorem subd593d1fe9792_0 : localRefute wiresExtrad593d1fe9792 91542 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_1 : localRefute wiresExtrad593d1fe9792 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_2 : localRefute wiresExtrad593d1fe9792 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_3 : localRefute wiresExtrad593d1fe9792 14380416 7 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_4 : localRefute wiresExtrad593d1fe9792 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_5 : localRefute wiresExtrad593d1fe9792 29127 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_6 : localRefute wiresExtrad593d1fe9792 158118 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_7 : localRefute wiresExtrad593d1fe9792 6125015 8 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_8 : localRefute wiresExtrad593d1fe9792 10119552 6 1 := verifiedCut (by decide +kernel)
private theorem subd593d1fe9792_9 : localRefute wiresExtrad593d1fe9792 13315250 7 1 := verifiedCut (by decide +kernel)
theorem validExtrad593d1fe9792 : ∀ p ∈ pricesExtrad593d1fe9792, localRefute wiresExtrad593d1fe9792 p.1 (p.2-1) 1 := ball_cons subd593d1fe9792_0 (ball_cons subd593d1fe9792_1 (ball_cons subd593d1fe9792_2 (ball_cons subd593d1fe9792_3 (ball_cons subd593d1fe9792_4 (ball_cons subd593d1fe9792_5 (ball_cons subd593d1fe9792_6 (ball_cons subd593d1fe9792_7 (ball_cons subd593d1fe9792_8 (ball_cons subd593d1fe9792_9 (ball_nil))))))))))
def wordsExtrad593d1fe9792 := inputWords wiresExtrad593d1fe9792 14646775 13976805 pricesExtrad593d1fe9792
def rootsExtrad593d1fe9792 := initialStates wordsExtrad593d1fe9792 0xffffffffffffffffffffffff 0x820820820820820 0x8a38638e38a38e3 10
theorem settingsExtrad593d1fe9792 : checkInputs wiresExtrad593d1fe9792 14646775 13976805 669970 0xffffffffffffffffffffffff 0x820820820820820 0x8a38638e38a38e3 10 pricesExtrad593d1fe9792 wordsExtrad593d1fe9792 = true := by decide +kernel
def childd593d1fe9792B := rootsExtrad593d1fe9792.flatMap (kidsLB 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
def childd593d1fe9792U := rootsExtrad593d1fe9792.flatMap (kidsLU 14646775 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
