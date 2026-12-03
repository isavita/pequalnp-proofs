import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraeb618e921e32 : List ℕ := [3392, 217088, 67125504, 268502016, 805506048, 889192448]
def pricesExtraeb618e921e32 : List (ℕ × ℕ) := [(153920, 5), (822086720, 5), (805502976, 4), (83906880, 5), (822287424, 6), (620910912, 6), (20800, 4), (805309440, 4), (220480, 6), (889195840, 6)]
private theorem subeb618e921e32_0 : localRefute wiresExtraeb618e921e32 153920 4 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_1 : localRefute wiresExtraeb618e921e32 822086720 4 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_2 : localRefute wiresExtraeb618e921e32 805502976 3 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_3 : localRefute wiresExtraeb618e921e32 83906880 4 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_4 : localRefute wiresExtraeb618e921e32 822287424 5 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_5 : localRefute wiresExtraeb618e921e32 620910912 5 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_6 : localRefute wiresExtraeb618e921e32 20800 3 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_7 : localRefute wiresExtraeb618e921e32 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_8 : localRefute wiresExtraeb618e921e32 220480 5 1 := verifiedCut (by decide +kernel)
private theorem subeb618e921e32_9 : localRefute wiresExtraeb618e921e32 889195840 5 1 := verifiedCut (by decide +kernel)
theorem validExtraeb618e921e32 : ∀ p ∈ pricesExtraeb618e921e32, localRefute wiresExtraeb618e921e32 p.1 (p.2-1) 1 := ball_cons subeb618e921e32_0 (ball_cons subeb618e921e32_1 (ball_cons subeb618e921e32_2 (ball_cons subeb618e921e32_3 (ball_cons subeb618e921e32_4 (ball_cons subeb618e921e32_5 (ball_cons subeb618e921e32_6 (ball_cons subeb618e921e32_7 (ball_cons subeb618e921e32_8 (ball_cons subeb618e921e32_9 (ball_nil))))))))))
def wordsExtraeb618e921e32 := inputWords wiresExtraeb618e921e32 889412928 620840000 pricesExtraeb618e921e32
def rootsExtraeb618e921e32 := initialStates wordsExtraeb618e921e32 0x7ffffffff 0x820820820820820 0x8a29248a28e48e3 8
theorem settingsExtraeb618e921e32 : checkInputs wiresExtraeb618e921e32 889412928 620840000 268572928 0x7ffffffff 0x820820820820820 0x8a29248a28e48e3 8 pricesExtraeb618e921e32 wordsExtraeb618e921e32 = true := by decide +kernel
def childeb618e921e32B := rootsExtraeb618e921e32.flatMap (kidsLB 889412928 0x7ffffffff 0x820820820820820 7)
def childeb618e921e32U := rootsExtraeb618e921e32.flatMap (kidsLU 889412928 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
