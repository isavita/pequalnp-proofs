import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraed553dfde07f : List ℕ := [253952, 16252928, 34090880, 68174080, 136348160, 272696320, 545392640]
def pricesExtraed553dfde07f : List (ℕ × ℕ) := [(436315776, 7), (443025024, 7), (839068800, 7), (503441280, 8), (511182720, 8), (906194304, 8), (988286592, 8), (973319808, 8), (443131520, 8), (852176000, 8)]
private theorem subed553dfde07f_0 : localRefute wiresExtraed553dfde07f 436315776 6 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_1 : localRefute wiresExtraed553dfde07f 443025024 6 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_2 : localRefute wiresExtraed553dfde07f 839068800 6 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_3 : localRefute wiresExtraed553dfde07f 503441280 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_4 : localRefute wiresExtraed553dfde07f 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_5 : localRefute wiresExtraed553dfde07f 906194304 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_6 : localRefute wiresExtraed553dfde07f 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_7 : localRefute wiresExtraed553dfde07f 973319808 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_8 : localRefute wiresExtraed553dfde07f 443131520 7 1 := verifiedCut (by decide +kernel)
private theorem subed553dfde07f_9 : localRefute wiresExtraed553dfde07f 852176000 7 1 := verifiedCut (by decide +kernel)
theorem validExtraed553dfde07f : ∀ p ∈ pricesExtraed553dfde07f, localRefute wiresExtraed553dfde07f p.1 (p.2-1) 1 := ball_cons subed553dfde07f_0 (ball_cons subed553dfde07f_1 (ball_cons subed553dfde07f_2 (ball_cons subed553dfde07f_3 (ball_cons subed553dfde07f_4 (ball_cons subed553dfde07f_5 (ball_cons subed553dfde07f_6 (ball_cons subed553dfde07f_7 (ball_cons subed553dfde07f_8 (ball_cons subed553dfde07f_9 (ball_nil))))))))))
def wordsExtraed553dfde07f := inputWords wiresExtraed553dfde07f 1056698240 785466496 pricesExtraed553dfde07f
def rootsExtraed553dfde07f := initialStates wordsExtraed553dfde07f 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e3 10
theorem settingsExtraed553dfde07f : checkInputs wiresExtraed553dfde07f 1056698240 785466496 271231744 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a38e3 10 pricesExtraed553dfde07f wordsExtraed553dfde07f = true := by decide +kernel
def childed553dfde07fB := rootsExtraed553dfde07f.flatMap (kidsLB 1056698240 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childed553dfde07fU := rootsExtraed553dfde07f.flatMap (kidsLU 1056698240 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
