import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrafeef06240eb6 : List ℕ := [1472, 94208, 385875968, 2181132416, 4362092800, 17448371200, 24696061952]
def pricesExtrafeef06240eb6 : List (ℕ × ℕ) := [(24696157632, 7), (25082032128, 7), (22900901184, 6), (25081939392, 7), (22548665664, 7), (22900985856, 7), (22900987200, 8), (117469632, 5), (20719940800, 6), (7516221440, 4)]
private theorem subfeef06240eb6_0 : localRefute wiresExtrafeef06240eb6 24696157632 6 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_1 : localRefute wiresExtrafeef06240eb6 25082032128 6 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_2 : localRefute wiresExtrafeef06240eb6 22900901184 5 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_3 : localRefute wiresExtrafeef06240eb6 25081939392 6 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_4 : localRefute wiresExtrafeef06240eb6 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_5 : localRefute wiresExtrafeef06240eb6 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_6 : localRefute wiresExtrafeef06240eb6 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_7 : localRefute wiresExtrafeef06240eb6 117469632 4 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_8 : localRefute wiresExtrafeef06240eb6 20719940800 5 1 := verifiedCut (by decide +kernel)
private theorem subfeef06240eb6_9 : localRefute wiresExtrafeef06240eb6 7516221440 3 1 := verifiedCut (by decide +kernel)
theorem validExtrafeef06240eb6 : ∀ p ∈ pricesExtrafeef06240eb6, localRefute wiresExtrafeef06240eb6 p.1 (p.2-1) 1 := ball_cons subfeef06240eb6_0 (ball_cons subfeef06240eb6_1 (ball_cons subfeef06240eb6_2 (ball_cons subfeef06240eb6_3 (ball_cons subfeef06240eb6_4 (ball_cons subfeef06240eb6_5 (ball_cons subfeef06240eb6_6 (ball_cons subfeef06240eb6_7 (ball_cons subfeef06240eb6_8 (ball_cons subfeef06240eb6_9 (ball_nil))))))))))
def wordsExtrafeef06240eb6 := inputWords wiresExtrafeef06240eb6 25082033600 1191265472 pricesExtrafeef06240eb6
def rootsExtrafeef06240eb6 := initialStates wordsExtrafeef06240eb6 0x7fffffffffffffff 0x820820820820820 0x9639218a28a38a2 9
theorem settingsExtrafeef06240eb6 : checkInputs wiresExtrafeef06240eb6 25082033600 1191265472 23890768128 0x7fffffffffffffff 0x820820820820820 0x9639218a28a38a2 9 pricesExtrafeef06240eb6 wordsExtrafeef06240eb6 = true := by decide +kernel
def childfeef06240eb6B := rootsExtrafeef06240eb6.flatMap (kidsLB 25082033600 0x7fffffffffffffff 0x820820820820820 8)
def childfeef06240eb6U := rootsExtrafeef06240eb6.flatMap (kidsLU 25082033600 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
