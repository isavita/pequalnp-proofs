import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracdbcab5371ef : List ℕ := [3200, 13107200, 34078850, 272630800, 838860800]
def pricesExtracdbcab5371ef : List (ℕ × ℕ) := [(13110450, 7), (838864050, 7), (851968050, 6), (2210, 4), (3120, 4), (12586032, 5), (570427554, 5), (3250, 5), (851971200, 6), (8915072, 4)]
private theorem subcdbcab5371ef_0 : localRefute wiresExtracdbcab5371ef 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_1 : localRefute wiresExtracdbcab5371ef 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_2 : localRefute wiresExtracdbcab5371ef 851968050 5 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_3 : localRefute wiresExtracdbcab5371ef 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_4 : localRefute wiresExtracdbcab5371ef 3120 3 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_5 : localRefute wiresExtracdbcab5371ef 12586032 4 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_6 : localRefute wiresExtracdbcab5371ef 570427554 4 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_7 : localRefute wiresExtracdbcab5371ef 3250 4 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_8 : localRefute wiresExtracdbcab5371ef 851971200 5 1 := verifiedCut (by decide +kernel)
private theorem subcdbcab5371ef_9 : localRefute wiresExtracdbcab5371ef 8915072 3 1 := verifiedCut (by decide +kernel)
theorem validExtracdbcab5371ef : ∀ p ∈ pricesExtracdbcab5371ef, localRefute wiresExtracdbcab5371ef p.1 (p.2-1) 1 := ball_cons subcdbcab5371ef_0 (ball_cons subcdbcab5371ef_1 (ball_cons subcdbcab5371ef_2 (ball_cons subcdbcab5371ef_3 (ball_cons subcdbcab5371ef_4 (ball_cons subcdbcab5371ef_5 (ball_cons subcdbcab5371ef_6 (ball_cons subcdbcab5371ef_7 (ball_cons subcdbcab5371ef_8 (ball_cons subcdbcab5371ef_9 (ball_nil))))))))))
def wordsExtracdbcab5371ef := inputWords wiresExtracdbcab5371ef 851971250 583009440 pricesExtracdbcab5371ef
def rootsExtracdbcab5371ef := initialStates wordsExtracdbcab5371ef 0x7ffffffff 0x820820820820820 0x9228e38e4922861 8
theorem settingsExtracdbcab5371ef : checkInputs wiresExtracdbcab5371ef 851971250 583009440 268961810 0x7ffffffff 0x820820820820820 0x9228e38e4922861 8 pricesExtracdbcab5371ef wordsExtracdbcab5371ef = true := by decide +kernel
def childcdbcab5371efB := rootsExtracdbcab5371ef.flatMap (kidsLB 851971250 0x7ffffffff 0x820820820820820 7)
def childcdbcab5371efU := rootsExtracdbcab5371ef.flatMap (kidsLU 851971250 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
