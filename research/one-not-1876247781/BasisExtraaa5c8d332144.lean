import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraaa5c8d332144 : List ℕ := [3392, 217088, 4296032512, 17184130048, 34373765120, 56908316672]
def pricesExtraaa5c8d332144 : List (ℕ × ℕ) := [(52626398272, 8), (9853248, 6), (22548665664, 7), (56922427392, 7), (39738298368, 6), (52626395136, 6), (39738300736, 7), (14114112, 7), (56908537152, 8), (56922213696, 6)]
private theorem subaa5c8d332144_0 : localRefute wiresExtraaa5c8d332144 52626398272 7 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_1 : localRefute wiresExtraaa5c8d332144 9853248 5 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_2 : localRefute wiresExtraaa5c8d332144 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_3 : localRefute wiresExtraaa5c8d332144 56922427392 6 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_4 : localRefute wiresExtraaa5c8d332144 39738298368 5 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_5 : localRefute wiresExtraaa5c8d332144 52626395136 5 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_6 : localRefute wiresExtraaa5c8d332144 39738300736 6 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_7 : localRefute wiresExtraaa5c8d332144 14114112 6 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_8 : localRefute wiresExtraaa5c8d332144 56908537152 7 1 := verifiedCut (by decide +kernel)
private theorem subaa5c8d332144_9 : localRefute wiresExtraaa5c8d332144 56922213696 5 1 := verifiedCut (by decide +kernel)
theorem validExtraaa5c8d332144 : ∀ p ∈ pricesExtraaa5c8d332144, localRefute wiresExtraaa5c8d332144 p.1 (p.2-1) 1 := ball_cons subaa5c8d332144_0 (ball_cons subaa5c8d332144_1 (ball_cons subaa5c8d332144_2 (ball_cons subaa5c8d332144_3 (ball_cons subaa5c8d332144_4 (ball_cons subaa5c8d332144_5 (ball_cons subaa5c8d332144_6 (ball_cons subaa5c8d332144_7 (ball_cons subaa5c8d332144_8 (ball_cons subaa5c8d332144_9 (ball_nil))))))))))
def wordsExtraaa5c8d332144 := inputWords wiresExtraaa5c8d332144 56922430784 1087718464 pricesExtraaa5c8d332144
def rootsExtraaa5c8d332144 := initialStates wordsExtraaa5c8d332144 0x7fffffffffffffff 0x820820820820820 0x8e18a28e38a28e1 9
theorem settingsExtraaa5c8d332144 : checkInputs wiresExtraaa5c8d332144 56922430784 1087718464 55834712320 0x7fffffffffffffff 0x820820820820820 0x8e18a28e38a28e1 9 pricesExtraaa5c8d332144 wordsExtraaa5c8d332144 = true := by decide +kernel
def childaa5c8d332144B := rootsExtraaa5c8d332144.flatMap (kidsLB 56922430784 0x7fffffffffffffff 0x820820820820820 8)
def childaa5c8d332144U := rootsExtraaa5c8d332144.flatMap (kidsLU 56922430784 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
