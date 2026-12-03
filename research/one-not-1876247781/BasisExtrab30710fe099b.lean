import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab30710fe099b : List ℕ := [51, 13369344, 17043521, 34087042, 272696336, 272839696, 545392672, 855638016]
def pricesExtrab30710fe099b : List (ℕ × ℕ) := [(13315250, 8), (839068850, 8), (579479680, 6), (2210, 4), (869219520, 8), (9320675, 7), (79059, 6), (9177280, 5), (596379875, 7), (587348195, 7)]
private theorem subb30710fe099b_0 : localRefute wiresExtrab30710fe099b 13315250 7 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_1 : localRefute wiresExtrab30710fe099b 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_2 : localRefute wiresExtrab30710fe099b 579479680 5 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_3 : localRefute wiresExtrab30710fe099b 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_4 : localRefute wiresExtrab30710fe099b 869219520 7 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_5 : localRefute wiresExtrab30710fe099b 9320675 6 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_6 : localRefute wiresExtrab30710fe099b 79059 5 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_7 : localRefute wiresExtrab30710fe099b 9177280 4 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_8 : localRefute wiresExtrab30710fe099b 596379875 6 1 := verifiedCut (by decide +kernel)
private theorem subb30710fe099b_9 : localRefute wiresExtrab30710fe099b 587348195 6 1 := verifiedCut (by decide +kernel)
theorem validExtrab30710fe099b : ∀ p ∈ pricesExtrab30710fe099b, localRefute wiresExtrab30710fe099b p.1 (p.2-1) 1 := ball_cons subb30710fe099b_0 (ball_cons subb30710fe099b_1 (ball_cons subb30710fe099b_2 (ball_cons subb30710fe099b_3 (ball_cons subb30710fe099b_4 (ball_cons subb30710fe099b_5 (ball_cons subb30710fe099b_6 (ball_cons subb30710fe099b_7 (ball_cons subb30710fe099b_8 (ball_cons subb30710fe099b_9 (ball_nil))))))))))
def wordsExtrab30710fe099b := inputWords wiresExtrab30710fe099b 869219571 600114401 pricesExtrab30710fe099b
def rootsExtrab30710fe099b := initialStates wordsExtrab30710fe099b 0xffffffffffffffffffffffff 0x820820820820820 0x8e39648e29a48a2 10
theorem settingsExtrab30710fe099b : checkInputs wiresExtrab30710fe099b 869219571 600114401 269105170 0xffffffffffffffffffffffff 0x820820820820820 0x8e39648e29a48a2 10 pricesExtrab30710fe099b wordsExtrab30710fe099b = true := by decide +kernel
def childb30710fe099bB := rootsExtrab30710fe099b.flatMap (kidsLB 869219571 0xffffffffffffffffffffffff 0x820820820820820 9)
def childb30710fe099bU := rootsExtrab30710fe099b.flatMap (kidsLU 869219571 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
