import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab22853755a13 : List ℕ := [31, 1984, 532610, 1065220, 2224648, 4260880]
def pricesExtrab22853755a13 : List (ℕ × ℕ) := [(3994560, 8), (7722845, 8), (7190235, 8), (6125015, 9), (5592405, 8), (1864128, 7), (8255424, 8), (120669, 8), (6124992, 8), (6656025, 5)]
private theorem subb22853755a13_0 : localRefute wiresExtrab22853755a13 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_1 : localRefute wiresExtrab22853755a13 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_2 : localRefute wiresExtrab22853755a13 7190235 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_3 : localRefute wiresExtrab22853755a13 6125015 8 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_4 : localRefute wiresExtrab22853755a13 5592405 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_5 : localRefute wiresExtrab22853755a13 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_6 : localRefute wiresExtrab22853755a13 8255424 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_7 : localRefute wiresExtrab22853755a13 120669 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_8 : localRefute wiresExtrab22853755a13 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem subb22853755a13_9 : localRefute wiresExtrab22853755a13 6656025 4 1 := verifiedCut (by decide +kernel)
theorem validExtrab22853755a13 : ∀ p ∈ pricesExtrab22853755a13, localRefute wiresExtrab22853755a13 p.1 (p.2-1) 1 := ball_cons subb22853755a13_0 (ball_cons subb22853755a13_1 (ball_cons subb22853755a13_2 (ball_cons subb22853755a13_3 (ball_cons subb22853755a13_4 (ball_cons subb22853755a13_5 (ball_cons subb22853755a13_6 (ball_cons subb22853755a13_7 (ball_cons subb22853755a13_8 (ball_cons subb22853755a13_9 (ball_nil))))))))))
def wordsExtrab22853755a13 := inputWords wiresExtrab22853755a13 8255455 5588165 pricesExtrab22853755a13
def rootsExtrab22853755a13 := initialStates wordsExtrab22853755a13 0xfffffffffffffffffffffffff 0x820820820820820 0x9628a28e28628a2 10
theorem settingsExtrab22853755a13 : checkInputs wiresExtrab22853755a13 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x9628a28e28628a2 10 pricesExtrab22853755a13 wordsExtrab22853755a13 = true := by decide +kernel
def childb22853755a13B := rootsExtrab22853755a13.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childb22853755a13U := rootsExtrab22853755a13.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
