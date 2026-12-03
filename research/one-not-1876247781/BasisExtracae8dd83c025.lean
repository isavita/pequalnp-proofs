import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracae8dd83c025 : List ℕ := [62, 3968, 1065220, 4260880, 8521760, 16286216]
def pricesExtracae8dd83c025 : List (ℕ × ℕ) := [(12249984, 8), (15445690, 8), (158118, 7), (7989150, 8), (14380470, 9), (257982, 9), (12250030, 8), (14380416, 8), (10119552, 7), (16510848, 8)]
private theorem subcae8dd83c025_0 : localRefute wiresExtracae8dd83c025 12249984 7 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_1 : localRefute wiresExtracae8dd83c025 15445690 7 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_2 : localRefute wiresExtracae8dd83c025 158118 6 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_3 : localRefute wiresExtracae8dd83c025 7989150 7 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_4 : localRefute wiresExtracae8dd83c025 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_5 : localRefute wiresExtracae8dd83c025 257982 8 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_6 : localRefute wiresExtracae8dd83c025 12250030 7 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_7 : localRefute wiresExtracae8dd83c025 14380416 7 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_8 : localRefute wiresExtracae8dd83c025 10119552 6 1 := verifiedCut (by decide +kernel)
private theorem subcae8dd83c025_9 : localRefute wiresExtracae8dd83c025 16510848 7 1 := verifiedCut (by decide +kernel)
theorem validExtracae8dd83c025 : ∀ p ∈ pricesExtracae8dd83c025, localRefute wiresExtracae8dd83c025 p.1 (p.2-1) 1 := ball_cons subcae8dd83c025_0 (ball_cons subcae8dd83c025_1 (ball_cons subcae8dd83c025_2 (ball_cons subcae8dd83c025_3 (ball_cons subcae8dd83c025_4 (ball_cons subcae8dd83c025_5 (ball_cons subcae8dd83c025_6 (ball_cons subcae8dd83c025_7 (ball_cons subcae8dd83c025_8 (ball_cons subcae8dd83c025_9 (ball_nil))))))))))
def wordsExtracae8dd83c025 := inputWords wiresExtracae8dd83c025 16510910 13714596 pricesExtracae8dd83c025
def rootsExtracae8dd83c025 := initialStates wordsExtracae8dd83c025 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28618a38a2 10
theorem settingsExtracae8dd83c025 : checkInputs wiresExtracae8dd83c025 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28618a38a2 10 pricesExtracae8dd83c025 wordsExtracae8dd83c025 = true := by decide +kernel
def childcae8dd83c025B := rootsExtracae8dd83c025.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childcae8dd83c025U := rootsExtracae8dd83c025.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
