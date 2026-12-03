import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraa2e6f170c2ee : List ℕ := [29, 1856, 118784, 4362092804, 8724185608, 17448371216, 31155294273]
def pricesExtraa2e6f170c2ee : List (ℕ × ℕ) := [(27263080000, 8), (22900987200, 8), (31625054045, 9), (31625170944, 8), (31625172800, 9), (27263080025, 9), (469878528, 7), (14176801613, 8), (31625170973, 8), (31625054016, 7)]
private theorem suba2e6f170c2ee_0 : localRefute wiresExtraa2e6f170c2ee 27263080000 7 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_1 : localRefute wiresExtraa2e6f170c2ee 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_2 : localRefute wiresExtraa2e6f170c2ee 31625054045 8 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_3 : localRefute wiresExtraa2e6f170c2ee 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_4 : localRefute wiresExtraa2e6f170c2ee 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_5 : localRefute wiresExtraa2e6f170c2ee 27263080025 8 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_6 : localRefute wiresExtraa2e6f170c2ee 469878528 6 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_7 : localRefute wiresExtraa2e6f170c2ee 14176801613 7 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_8 : localRefute wiresExtraa2e6f170c2ee 31625170973 7 1 := verifiedCut (by decide +kernel)
private theorem suba2e6f170c2ee_9 : localRefute wiresExtraa2e6f170c2ee 31625054016 6 1 := verifiedCut (by decide +kernel)
theorem validExtraa2e6f170c2ee : ∀ p ∈ pricesExtraa2e6f170c2ee, localRefute wiresExtraa2e6f170c2ee p.1 (p.2-1) 1 := ball_cons suba2e6f170c2ee_0 (ball_cons suba2e6f170c2ee_1 (ball_cons suba2e6f170c2ee_2 (ball_cons suba2e6f170c2ee_3 (ball_cons suba2e6f170c2ee_4 (ball_cons suba2e6f170c2ee_5 (ball_cons suba2e6f170c2ee_6 (ball_cons suba2e6f170c2ee_7 (ball_cons suba2e6f170c2ee_8 (ball_cons suba2e6f170c2ee_9 (ball_nil))))))))))
def wordsExtraa2e6f170c2ee := inputWords wiresExtraa2e6f170c2ee 31625172829 1291928645 pricesExtraa2e6f170c2ee
def rootsExtraa2e6f170c2ee := initialStates wordsExtraa2e6f170c2ee 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a38618a18a2 10
theorem settingsExtraa2e6f170c2ee : checkInputs wiresExtraa2e6f170c2ee 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a38618a18a2 10 pricesExtraa2e6f170c2ee wordsExtraa2e6f170c2ee = true := by decide +kernel
def childa2e6f170c2eeB := rootsExtraa2e6f170c2ee.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childa2e6f170c2eeU := rootsExtraa2e6f170c2ee.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
