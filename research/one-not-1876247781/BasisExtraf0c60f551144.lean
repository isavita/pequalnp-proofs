import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf0c60f551144 : List ℕ := [23, 6029312, 34078850, 272630800, 386138177]
def pricesExtraf0c60f551144 : List (ℕ × ℕ) := [(385877463, 8), (391906752, 8), (5768598, 8), (369100182, 8), (374867350, 8), (6030807, 8), (119275975, 6), (357827925, 6), (352322880, 4), (455, 5)]
private theorem subf0c60f551144_0 : localRefute wiresExtraf0c60f551144 385877463 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_1 : localRefute wiresExtraf0c60f551144 391906752 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_2 : localRefute wiresExtraf0c60f551144 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_3 : localRefute wiresExtraf0c60f551144 369100182 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_4 : localRefute wiresExtraf0c60f551144 374867350 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_5 : localRefute wiresExtraf0c60f551144 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_6 : localRefute wiresExtraf0c60f551144 119275975 5 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_7 : localRefute wiresExtraf0c60f551144 357827925 5 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_8 : localRefute wiresExtraf0c60f551144 352322880 3 1 := verifiedCut (by decide +kernel)
private theorem subf0c60f551144_9 : localRefute wiresExtraf0c60f551144 455 4 1 := verifiedCut (by decide +kernel)
theorem validExtraf0c60f551144 : ∀ p ∈ pricesExtraf0c60f551144, localRefute wiresExtraf0c60f551144 p.1 (p.2-1) 1 := ball_cons subf0c60f551144_0 (ball_cons subf0c60f551144_1 (ball_cons subf0c60f551144_2 (ball_cons subf0c60f551144_3 (ball_cons subf0c60f551144_4 (ball_cons subf0c60f551144_5 (ball_cons subf0c60f551144_6 (ball_cons subf0c60f551144_7 (ball_cons subf0c60f551144_8 (ball_cons subf0c60f551144_9 (ball_nil))))))))))
def wordsExtraf0c60f551144 := inputWords wiresExtraf0c60f551144 391906775 122946757 pricesExtraf0c60f551144
def rootsExtraf0c60f551144 := initialStates wordsExtraf0c60f551144 0x7fffffffffffff 0x820820820820820 0x9258e3861861861 9
theorem settingsExtraf0c60f551144 : checkInputs wiresExtraf0c60f551144 391906775 122946757 268960018 0x7fffffffffffff 0x820820820820820 0x9258e3861861861 9 pricesExtraf0c60f551144 wordsExtraf0c60f551144 = true := by decide +kernel
def childf0c60f551144B := rootsExtraf0c60f551144.flatMap (kidsLB 391906775 0x7fffffffffffff 0x820820820820820 8)
def childf0c60f551144U := rootsExtraf0c60f551144.flatMap (kidsLU 391906775 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
