import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf372b4ef0d75 : List ℕ := [3968, 33562754, 67125508, 134472200, 268502032, 1040187392]
def pricesExtraf372b4ef0d75 : List (ℕ × ℕ) := [(241338, 8), (973319866, 9), (208050, 8), (1006882620, 8), (771943342, 8), (216372, 7), (838864050, 7), (906194358, 9), (191406, 7), (249660, 7)]
private theorem subf372b4ef0d75_0 : localRefute wiresExtraf372b4ef0d75 241338 7 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_1 : localRefute wiresExtraf372b4ef0d75 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_2 : localRefute wiresExtraf372b4ef0d75 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_3 : localRefute wiresExtraf372b4ef0d75 1006882620 7 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_4 : localRefute wiresExtraf372b4ef0d75 771943342 7 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_5 : localRefute wiresExtraf372b4ef0d75 216372 6 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_6 : localRefute wiresExtraf372b4ef0d75 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_7 : localRefute wiresExtraf372b4ef0d75 906194358 8 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_8 : localRefute wiresExtraf372b4ef0d75 191406 6 1 := verifiedCut (by decide +kernel)
private theorem subf372b4ef0d75_9 : localRefute wiresExtraf372b4ef0d75 249660 6 1 := verifiedCut (by decide +kernel)
theorem validExtraf372b4ef0d75 : ∀ p ∈ pricesExtraf372b4ef0d75, localRefute wiresExtraf372b4ef0d75 p.1 (p.2-1) 1 := ball_cons subf372b4ef0d75_0 (ball_cons subf372b4ef0d75_1 (ball_cons subf372b4ef0d75_2 (ball_cons subf372b4ef0d75_3 (ball_cons subf372b4ef0d75_4 (ball_cons subf372b4ef0d75_5 (ball_cons subf372b4ef0d75_6 (ball_cons subf372b4ef0d75_7 (ball_cons subf372b4ef0d75_8 (ball_cons subf372b4ef0d75_9 (ball_nil))))))))))
def wordsExtraf372b4ef0d75 := inputWords wiresExtraf372b4ef0d75 1040445374 771835044 pricesExtraf372b4ef0d75
def rootsExtraf372b4ef0d75 := initialStates wordsExtraf372b4ef0d75 0xfffffffffffffffffffffffff 0x820820820820820 0x8e38638e28a2862 10
theorem settingsExtraf372b4ef0d75 : checkInputs wiresExtraf372b4ef0d75 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 0x820820820820820 0x8e38638e28a2862 10 pricesExtraf372b4ef0d75 wordsExtraf372b4ef0d75 = true := by decide +kernel
def childf372b4ef0d75B := rootsExtraf372b4ef0d75.flatMap (kidsLB 1040445374 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childf372b4ef0d75U := rootsExtraf372b4ef0d75.flatMap (kidsLU 1040445374 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
