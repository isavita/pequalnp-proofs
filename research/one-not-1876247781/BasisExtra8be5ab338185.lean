import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra8be5ab338185 : List ℕ := [23, 94208, 1074008129, 2148016258, 4296032516, 17184130064, 17185965072, 24696061952]
def pricesExtra8be5ab338185 : List (ℕ × ℕ) := [(29127, 7), (5768598, 7), (7518056896, 8), (1864128, 7), (7516221895, 8), (1864135, 8), (23628088726, 8), (5592405, 7), (5059795, 7), (6442451334, 5)]
private theorem sub8be5ab338185_0 : localRefute wiresExtra8be5ab338185 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_1 : localRefute wiresExtra8be5ab338185 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_2 : localRefute wiresExtra8be5ab338185 7518056896 7 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_3 : localRefute wiresExtra8be5ab338185 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_4 : localRefute wiresExtra8be5ab338185 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_5 : localRefute wiresExtra8be5ab338185 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_6 : localRefute wiresExtra8be5ab338185 23628088726 7 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_7 : localRefute wiresExtra8be5ab338185 5592405 6 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_8 : localRefute wiresExtra8be5ab338185 5059795 6 1 := verifiedCut (by decide +kernel)
private theorem sub8be5ab338185_9 : localRefute wiresExtra8be5ab338185 6442451334 4 1 := verifiedCut (by decide +kernel)
theorem validExtra8be5ab338185 : ∀ p ∈ pricesExtra8be5ab338185, localRefute wiresExtra8be5ab338185 p.1 (p.2-1) 1 := ball_cons sub8be5ab338185_0 (ball_cons sub8be5ab338185_1 (ball_cons sub8be5ab338185_2 (ball_cons sub8be5ab338185_3 (ball_cons sub8be5ab338185_4 (ball_cons sub8be5ab338185_5 (ball_cons sub8be5ab338185_6 (ball_cons sub8be5ab338185_7 (ball_cons sub8be5ab338185_8 (ball_cons sub8be5ab338185_9 (ball_nil))))))))))
def wordsExtra8be5ab338185 := inputWords wiresExtra8be5ab338185 24702186967 1079329989 pricesExtra8be5ab338185
def rootsExtra8be5ab338185 := initialStates wordsExtra8be5ab338185 0x7ffffffffffffffffffffffff 0x820820820820820 0x9638e28a28e28e3 10
theorem settingsExtra8be5ab338185 : checkInputs wiresExtra8be5ab338185 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x9638e28a28e28e3 10 pricesExtra8be5ab338185 wordsExtra8be5ab338185 = true := by decide +kernel
def child8be5ab338185B := rootsExtra8be5ab338185.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child8be5ab338185U := rootsExtra8be5ab338185.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
