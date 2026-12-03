import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraded26bd23788 : List ℕ := [29, 1856, 118784, 4362092804, 8724185608, 17448371216, 31423796305]
def pricesExtraded26bd23788 : List (ℕ × ℕ) := [(22900987200, 8), (27263080000, 8), (31625170973, 9), (31625172800, 9), (27263080025, 9), (31625054045, 8), (285282304, 4), (14176800768, 6), (18253681728, 5), (22548665685, 8)]
private theorem subded26bd23788_0 : localRefute wiresExtraded26bd23788 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_1 : localRefute wiresExtraded26bd23788 27263080000 7 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_2 : localRefute wiresExtraded26bd23788 31625170973 8 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_3 : localRefute wiresExtraded26bd23788 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_4 : localRefute wiresExtraded26bd23788 27263080025 8 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_5 : localRefute wiresExtraded26bd23788 31625054045 7 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_6 : localRefute wiresExtraded26bd23788 285282304 3 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_7 : localRefute wiresExtraded26bd23788 14176800768 5 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_8 : localRefute wiresExtraded26bd23788 18253681728 4 1 := verifiedCut (by decide +kernel)
private theorem subded26bd23788_9 : localRefute wiresExtraded26bd23788 22548665685 7 1 := verifiedCut (by decide +kernel)
theorem validExtraded26bd23788 : ∀ p ∈ pricesExtraded26bd23788, localRefute wiresExtraded26bd23788 p.1 (p.2-1) 1 := ball_cons subded26bd23788_0 (ball_cons subded26bd23788_1 (ball_cons subded26bd23788_2 (ball_cons subded26bd23788_3 (ball_cons subded26bd23788_4 (ball_cons subded26bd23788_5 (ball_cons subded26bd23788_6 (ball_cons subded26bd23788_7 (ball_cons subded26bd23788_8 (ball_cons subded26bd23788_9 (ball_nil))))))))))
def wordsExtraded26bd23788 := inputWords wiresExtraded26bd23788 31625172829 1291928645 pricesExtraded26bd23788
def rootsExtraded26bd23788 := initialStates wordsExtraded26bd23788 0xfffffffffffffffffffffffff 0x820820820820820 0x8648e5860820861 9
theorem settingsExtraded26bd23788 : checkInputs wiresExtraded26bd23788 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8648e5860820861 9 pricesExtraded26bd23788 wordsExtraded26bd23788 = true := by decide +kernel
def childded26bd23788B := rootsExtraded26bd23788.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 8)
def childded26bd23788U := rootsExtraded26bd23788.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
