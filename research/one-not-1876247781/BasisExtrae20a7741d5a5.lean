import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae20a7741d5a5 : List ℕ := [3264, 208896, 13369344, 1074008129, 2148016258, 17184130064, 54760836288]
def pricesExtrae20a7741d5a5 : List (ℕ × ℕ) := [(53687299250, 8), (52613553265, 8), (54761045235, 9), (53700406450, 9), (208050, 8), (52626398321, 9), (54774205683, 8), (51552387120, 6), (54774411315, 8), (13110450, 7)]
private theorem sube20a7741d5a5_0 : localRefute wiresExtrae20a7741d5a5 53687299250 7 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_1 : localRefute wiresExtrae20a7741d5a5 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_2 : localRefute wiresExtrae20a7741d5a5 54761045235 8 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_3 : localRefute wiresExtrae20a7741d5a5 53700406450 8 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_4 : localRefute wiresExtrae20a7741d5a5 208050 7 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_5 : localRefute wiresExtrae20a7741d5a5 52626398321 8 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_6 : localRefute wiresExtrae20a7741d5a5 54774205683 7 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_7 : localRefute wiresExtrae20a7741d5a5 51552387120 5 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_8 : localRefute wiresExtrae20a7741d5a5 54774411315 7 1 := verifiedCut (by decide +kernel)
private theorem sube20a7741d5a5_9 : localRefute wiresExtrae20a7741d5a5 13110450 6 1 := verifiedCut (by decide +kernel)
theorem validExtrae20a7741d5a5 : ∀ p ∈ pricesExtrae20a7741d5a5, localRefute wiresExtrae20a7741d5a5 p.1 (p.2-1) 1 := ball_cons sube20a7741d5a5_0 (ball_cons sube20a7741d5a5_1 (ball_cons sube20a7741d5a5_2 (ball_cons sube20a7741d5a5_3 (ball_cons sube20a7741d5a5_4 (ball_cons sube20a7741d5a5_5 (ball_cons sube20a7741d5a5_6 (ball_cons sube20a7741d5a5_7 (ball_cons sube20a7741d5a5_8 (ball_cons sube20a7741d5a5_9 (ball_nil))))))))))
def wordsExtrae20a7741d5a5 := inputWords wiresExtrae20a7741d5a5 54774414579 1086653665 pricesExtrae20a7741d5a5
def rootsExtrae20a7741d5a5 := initialStates wordsExtrae20a7741d5a5 0xfffffffffffffffffffffffff 0x820820820820820 0x8e29228628618a2 10
theorem settingsExtrae20a7741d5a5 : checkInputs wiresExtrae20a7741d5a5 54774414579 1086653665 53687760914 0xfffffffffffffffffffffffff 0x820820820820820 0x8e29228628618a2 10 pricesExtrae20a7741d5a5 wordsExtrae20a7741d5a5 = true := by decide +kernel
def childe20a7741d5a5B := rootsExtrae20a7741d5a5.flatMap (kidsLB 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childe20a7741d5a5U := rootsExtrae20a7741d5a5.flatMap (kidsLU 54774414579 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
