import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab2cee0f1c38b : List ℕ := [23, 94208, 6029312, 2148016258, 4296032516, 17184130064, 24696328257]
def pricesExtrab2cee0f1c38b : List (ℕ × ℕ) := [(7516221895, 8), (22548665685, 8), (24702092759, 9), (24702186944, 9), (7518056896, 8), (24696157655, 9), (24696157632, 8), (24702092736, 8), (7518056903, 9), (91542, 7)]
private theorem subb2cee0f1c38b_0 : localRefute wiresExtrab2cee0f1c38b 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_1 : localRefute wiresExtrab2cee0f1c38b 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_2 : localRefute wiresExtrab2cee0f1c38b 24702092759 8 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_3 : localRefute wiresExtrab2cee0f1c38b 24702186944 8 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_4 : localRefute wiresExtrab2cee0f1c38b 7518056896 7 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_5 : localRefute wiresExtrab2cee0f1c38b 24696157655 8 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_6 : localRefute wiresExtrab2cee0f1c38b 24696157632 7 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_7 : localRefute wiresExtrab2cee0f1c38b 24702092736 7 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_8 : localRefute wiresExtrab2cee0f1c38b 7518056903 8 1 := verifiedCut (by decide +kernel)
private theorem subb2cee0f1c38b_9 : localRefute wiresExtrab2cee0f1c38b 91542 6 1 := verifiedCut (by decide +kernel)
theorem validExtrab2cee0f1c38b : ∀ p ∈ pricesExtrab2cee0f1c38b, localRefute wiresExtrab2cee0f1c38b p.1 (p.2-1) 1 := ball_cons subb2cee0f1c38b_0 (ball_cons subb2cee0f1c38b_1 (ball_cons subb2cee0f1c38b_2 (ball_cons subb2cee0f1c38b_3 (ball_cons subb2cee0f1c38b_4 (ball_cons subb2cee0f1c38b_5 (ball_cons subb2cee0f1c38b_6 (ball_cons subb2cee0f1c38b_7 (ball_cons subb2cee0f1c38b_8 (ball_cons subb2cee0f1c38b_9 (ball_nil))))))))))
def wordsExtrab2cee0f1c38b := inputWords wiresExtrab2cee0f1c38b 24702186967 1079329989 pricesExtrab2cee0f1c38b
def rootsExtrab2cee0f1c38b := initialStates wordsExtrab2cee0f1c38b 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e18a28628618a2 10
theorem settingsExtrab2cee0f1c38b : checkInputs wiresExtrab2cee0f1c38b 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e18a28628618a2 10 pricesExtrab2cee0f1c38b wordsExtrab2cee0f1c38b = true := by decide +kernel
def childb2cee0f1c38bB := rootsExtrab2cee0f1c38b.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childb2cee0f1c38bU := rootsExtrab2cee0f1c38b.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
