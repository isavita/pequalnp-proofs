import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae1a7b3982a1a : List ℕ := [6029312, 17039447, 34078850, 272630800, 385875968]
def pricesExtrae1a7b3982a1a : List (ℕ × ℕ) := [(6030807, 8), (385877463, 8), (5768598, 8), (369100182, 8), (374867350, 8), (119275968, 6), (357827925, 6), (455, 4), (340788480, 5), (1300, 4)]
private theorem sube1a7b3982a1a_0 : localRefute wiresExtrae1a7b3982a1a 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_1 : localRefute wiresExtrae1a7b3982a1a 385877463 7 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_2 : localRefute wiresExtrae1a7b3982a1a 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_3 : localRefute wiresExtrae1a7b3982a1a 369100182 7 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_4 : localRefute wiresExtrae1a7b3982a1a 374867350 7 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_5 : localRefute wiresExtrae1a7b3982a1a 119275968 5 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_6 : localRefute wiresExtrae1a7b3982a1a 357827925 5 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_7 : localRefute wiresExtrae1a7b3982a1a 455 3 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_8 : localRefute wiresExtrae1a7b3982a1a 340788480 4 1 := verifiedCut (by decide +kernel)
private theorem sube1a7b3982a1a_9 : localRefute wiresExtrae1a7b3982a1a 1300 3 1 := verifiedCut (by decide +kernel)
theorem validExtrae1a7b3982a1a : ∀ p ∈ pricesExtrae1a7b3982a1a, localRefute wiresExtrae1a7b3982a1a p.1 (p.2-1) 1 := ball_cons sube1a7b3982a1a_0 (ball_cons sube1a7b3982a1a_1 (ball_cons sube1a7b3982a1a_2 (ball_cons sube1a7b3982a1a_3 (ball_cons sube1a7b3982a1a_4 (ball_cons sube1a7b3982a1a_5 (ball_cons sube1a7b3982a1a_6 (ball_cons sube1a7b3982a1a_7 (ball_cons sube1a7b3982a1a_8 (ball_cons sube1a7b3982a1a_9 (ball_nil))))))))))
def wordsExtrae1a7b3982a1a := inputWords wiresExtrae1a7b3982a1a 391906775 122946757 pricesExtrae1a7b3982a1a
def rootsExtrae1a7b3982a1a := initialStates wordsExtrae1a7b3982a1a 0x7fffffffffffff 0x820820820820820 0x9649638e1861861 9
theorem settingsExtrae1a7b3982a1a : checkInputs wiresExtrae1a7b3982a1a 391906775 122946757 268960018 0x7fffffffffffff 0x820820820820820 0x9649638e1861861 9 pricesExtrae1a7b3982a1a wordsExtrae1a7b3982a1a = true := by decide +kernel
def childe1a7b3982a1aB := rootsExtrae1a7b3982a1a.flatMap (kidsLB 391906775 0x7fffffffffffff 0x820820820820820 8)
def childe1a7b3982a1aU := rootsExtrae1a7b3982a1a.flatMap (kidsLU 391906775 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
