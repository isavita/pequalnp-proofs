import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra8e9f313d933e : List ℕ := [29, 1856, 118784, 4781523204, 8724185608, 17448371216, 31138512896]
def pricesExtra8e9f313d933e : List (ℕ × ℕ) := [(22900985856, 7), (22900987200, 8), (31625170944, 8), (486541149, 7), (31625054016, 7), (22548664341, 7), (31138633536, 8), (31625172800, 8), (31625054045, 8), (31625170973, 8)]
private theorem sub8e9f313d933e_0 : localRefute wiresExtra8e9f313d933e 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_1 : localRefute wiresExtra8e9f313d933e 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_2 : localRefute wiresExtra8e9f313d933e 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_3 : localRefute wiresExtra8e9f313d933e 486541149 6 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_4 : localRefute wiresExtra8e9f313d933e 31625054016 6 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_5 : localRefute wiresExtra8e9f313d933e 22548664341 6 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_6 : localRefute wiresExtra8e9f313d933e 31138633536 7 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_7 : localRefute wiresExtra8e9f313d933e 31625172800 7 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_8 : localRefute wiresExtra8e9f313d933e 31625054045 7 1 := verifiedCut (by decide +kernel)
private theorem sub8e9f313d933e_9 : localRefute wiresExtra8e9f313d933e 31625170973 7 1 := verifiedCut (by decide +kernel)
theorem validExtra8e9f313d933e : ∀ p ∈ pricesExtra8e9f313d933e, localRefute wiresExtra8e9f313d933e p.1 (p.2-1) 1 := ball_cons sub8e9f313d933e_0 (ball_cons sub8e9f313d933e_1 (ball_cons sub8e9f313d933e_2 (ball_cons sub8e9f313d933e_3 (ball_cons sub8e9f313d933e_4 (ball_cons sub8e9f313d933e_5 (ball_cons sub8e9f313d933e_6 (ball_cons sub8e9f313d933e_7 (ball_cons sub8e9f313d933e_8 (ball_cons sub8e9f313d933e_9 (ball_nil))))))))))
def wordsExtra8e9f313d933e := inputWords wiresExtra8e9f313d933e 31625172829 1291928645 pricesExtra8e9f313d933e
def rootsExtra8e9f313d933e := initialStates wordsExtra8e9f313d933e 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28e38e28a3 10
theorem settingsExtra8e9f313d933e : checkInputs wiresExtra8e9f313d933e 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28e38e28a3 10 pricesExtra8e9f313d933e wordsExtra8e9f313d933e = true := by decide +kernel
def child8e9f313d933eB := rootsExtra8e9f313d933e.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child8e9f313d933eU := rootsExtra8e9f313d933e.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
