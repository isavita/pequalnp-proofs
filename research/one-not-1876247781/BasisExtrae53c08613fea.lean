import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae53c08613fea : List ℕ := [54, 221184, 14155776, 2148016258, 17184130064, 57990580256]
def pricesExtrae53c08613fea : List (ℕ × ℕ) := [(40802347430, 8), (91542, 8), (40812308864, 8), (57996217782, 9), (5768598, 8), (14380470, 9), (23628178838, 9), (57996217728, 7), (57982283190, 8), (57996438912, 8)]
private theorem sube53c08613fea_0 : localRefute wiresExtrae53c08613fea 40802347430 7 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_1 : localRefute wiresExtrae53c08613fea 91542 7 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_2 : localRefute wiresExtrae53c08613fea 40812308864 7 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_3 : localRefute wiresExtrae53c08613fea 57996217782 8 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_4 : localRefute wiresExtrae53c08613fea 5768598 7 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_5 : localRefute wiresExtrae53c08613fea 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_6 : localRefute wiresExtrae53c08613fea 23628178838 8 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_7 : localRefute wiresExtrae53c08613fea 57996217728 6 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_8 : localRefute wiresExtrae53c08613fea 57982283190 7 1 := verifiedCut (by decide +kernel)
private theorem sube53c08613fea_9 : localRefute wiresExtrae53c08613fea 57996438912 7 1 := verifiedCut (by decide +kernel)
theorem validExtrae53c08613fea : ∀ p ∈ pricesExtrae53c08613fea, localRefute wiresExtrae53c08613fea p.1 (p.2-1) 1 := ball_cons sube53c08613fea_0 (ball_cons sube53c08613fea_1 (ball_cons sube53c08613fea_2 (ball_cons sube53c08613fea_3 (ball_cons sube53c08613fea_4 (ball_cons sube53c08613fea_5 (ball_cons sube53c08613fea_6 (ball_cons sube53c08613fea_7 (ball_cons sube53c08613fea_8 (ball_cons sube53c08613fea_9 (ball_nil))))))))))
def wordsExtrae53c08613fea := inputWords wiresExtrae53c08613fea 57996438966 13714596 pricesExtrae53c08613fea
def rootsExtrae53c08613fea := initialStates wordsExtrae53c08613fea 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28e18628628a2 10
theorem settingsExtrae53c08613fea : checkInputs wiresExtrae53c08613fea 57996438966 13714596 57982724370 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28e18628628a2 10 pricesExtrae53c08613fea wordsExtrae53c08613fea = true := by decide +kernel
def childe53c08613feaB := rootsExtrae53c08613fea.flatMap (kidsLB 57996438966 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childe53c08613feaU := rootsExtrae53c08613fea.flatMap (kidsLU 57996438966 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
