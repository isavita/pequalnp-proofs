import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae17584d1efd2 : List ℕ := [31, 1984, 33562754, 67125508, 134345224, 268502032, 520093696]
def pricesExtrae17584d1efd2 : List (ℕ × ℕ) := [(486659904, 8), (120669, 7), (453097179, 8), (62415, 7), (486659933, 8), (419534400, 6), (128991, 8), (251720655, 8), (520222656, 8), (520220703, 7)]
private theorem sube17584d1efd2_0 : localRefute wiresExtrae17584d1efd2 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_1 : localRefute wiresExtrae17584d1efd2 120669 6 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_2 : localRefute wiresExtrae17584d1efd2 453097179 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_3 : localRefute wiresExtrae17584d1efd2 62415 6 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_4 : localRefute wiresExtrae17584d1efd2 486659933 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_5 : localRefute wiresExtrae17584d1efd2 419534400 5 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_6 : localRefute wiresExtrae17584d1efd2 128991 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_7 : localRefute wiresExtrae17584d1efd2 251720655 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_8 : localRefute wiresExtrae17584d1efd2 520222656 7 1 := verifiedCut (by decide +kernel)
private theorem sube17584d1efd2_9 : localRefute wiresExtrae17584d1efd2 520220703 6 1 := verifiedCut (by decide +kernel)
theorem validExtrae17584d1efd2 : ∀ p ∈ pricesExtrae17584d1efd2, localRefute wiresExtrae17584d1efd2 p.1 (p.2-1) 1 := ball_cons sube17584d1efd2_0 (ball_cons sube17584d1efd2_1 (ball_cons sube17584d1efd2_2 (ball_cons sube17584d1efd2_3 (ball_cons sube17584d1efd2_4 (ball_cons sube17584d1efd2_5 (ball_cons sube17584d1efd2_6 (ball_cons sube17584d1efd2_7 (ball_cons sube17584d1efd2_8 (ball_cons sube17584d1efd2_9 (ball_nil))))))))))
def wordsExtrae17584d1efd2 := inputWords wiresExtrae17584d1efd2 520222687 251741381 pricesExtrae17584d1efd2
def rootsExtrae17584d1efd2 := initialStates wordsExtrae17584d1efd2 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a29228e28e2 10
theorem settingsExtrae17584d1efd2 : checkInputs wiresExtrae17584d1efd2 520222687 251741381 268481306 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a29228e28e2 10 pricesExtrae17584d1efd2 wordsExtrae17584d1efd2 = true := by decide +kernel
def childe17584d1efd2B := rootsExtrae17584d1efd2.flatMap (kidsLB 520222687 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childe17584d1efd2U := rootsExtrae17584d1efd2.flatMap (kidsLU 520222687 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
