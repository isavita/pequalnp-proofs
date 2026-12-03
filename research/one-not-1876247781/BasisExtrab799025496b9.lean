import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab799025496b9 : List ℕ := [23, 94208, 385875968, 2181046402, 4362092804, 17448371216, 17448371664, 24696061952]
def pricesExtrab799025496b9 : List (ℕ × ℕ) := [(22548665664, 7), (7516221440, 5), (29127, 6), (83906880, 5), (318846163, 7), (24696157655, 8), (25082033600, 8), (25081939415, 8), (22548579669, 6), (22900901184, 6)]
private theorem subb799025496b9_0 : localRefute wiresExtrab799025496b9 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_1 : localRefute wiresExtrab799025496b9 7516221440 4 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_2 : localRefute wiresExtrab799025496b9 29127 5 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_3 : localRefute wiresExtrab799025496b9 83906880 4 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_4 : localRefute wiresExtrab799025496b9 318846163 6 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_5 : localRefute wiresExtrab799025496b9 24696157655 7 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_6 : localRefute wiresExtrab799025496b9 25082033600 7 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_7 : localRefute wiresExtrab799025496b9 25081939415 7 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_8 : localRefute wiresExtrab799025496b9 22548579669 5 1 := verifiedCut (by decide +kernel)
private theorem subb799025496b9_9 : localRefute wiresExtrab799025496b9 22900901184 5 1 := verifiedCut (by decide +kernel)
theorem validExtrab799025496b9 : ∀ p ∈ pricesExtrab799025496b9, localRefute wiresExtrab799025496b9 p.1 (p.2-1) 1 := ball_cons subb799025496b9_0 (ball_cons subb799025496b9_1 (ball_cons subb799025496b9_2 (ball_cons subb799025496b9_3 (ball_cons subb799025496b9_4 (ball_cons subb799025496b9_5 (ball_cons subb799025496b9_6 (ball_cons subb799025496b9_7 (ball_cons subb799025496b9_8 (ball_cons subb799025496b9_9 (ball_nil))))))))))
def wordsExtrab799025496b9 := inputWords wiresExtrab799025496b9 25082033623 1191265477 pricesExtrab799025496b9
def rootsExtrab799025496b9 := initialStates wordsExtrab799025496b9 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248a28a3964963 10
theorem settingsExtrab799025496b9 : checkInputs wiresExtrab799025496b9 25082033623 1191265477 23890768146 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248a28a3964963 10 pricesExtrab799025496b9 wordsExtrab799025496b9 = true := by decide +kernel
def childb799025496b9B := rootsExtrab799025496b9.flatMap (kidsLB 25082033623 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childb799025496b9U := rootsExtrab799025496b9.flatMap (kidsLU 25082033623 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
