import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae09784f75640 : List ℕ := [51, 3264, 34078850, 272630800, 817892400, 855638016]
def pricesExtrae09784f75640 : List (ℕ × ℕ) := [(869010624, 8), (13372659, 8), (851971200, 8), (9177280, 5), (12586032, 5), (834931825, 7), (817892352, 5), (12848241, 6), (596379840, 6), (834931776, 6)]
private theorem sube09784f75640_0 : localRefute wiresExtrae09784f75640 869010624 7 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_1 : localRefute wiresExtrae09784f75640 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_2 : localRefute wiresExtrae09784f75640 851971200 7 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_3 : localRefute wiresExtrae09784f75640 9177280 4 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_4 : localRefute wiresExtrae09784f75640 12586032 4 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_5 : localRefute wiresExtrae09784f75640 834931825 6 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_6 : localRefute wiresExtrae09784f75640 817892352 4 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_7 : localRefute wiresExtrae09784f75640 12848241 5 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_8 : localRefute wiresExtrae09784f75640 596379840 5 1 := verifiedCut (by decide +kernel)
private theorem sube09784f75640_9 : localRefute wiresExtrae09784f75640 834931776 5 1 := verifiedCut (by decide +kernel)
theorem validExtrae09784f75640 : ∀ p ∈ pricesExtrae09784f75640, localRefute wiresExtrae09784f75640 p.1 (p.2-1) 1 := ball_cons sube09784f75640_0 (ball_cons sube09784f75640_1 (ball_cons sube09784f75640_2 (ball_cons sube09784f75640_3 (ball_cons sube09784f75640_4 (ball_cons sube09784f75640_5 (ball_cons sube09784f75640_6 (ball_cons sube09784f75640_7 (ball_cons sube09784f75640_8 (ball_cons sube09784f75640_9 (ball_nil))))))))))
def wordsExtrae09784f75640 := inputWords wiresExtrae09784f75640 869010675 600048865 pricesExtrae09784f75640
def rootsExtrae09784f75640 := initialStates wordsExtrae09784f75640 0x7fffffffffffff 0x820820820820820 0x8e38e48a4921861 9
theorem settingsExtrae09784f75640 : checkInputs wiresExtrae09784f75640 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 0x8e38e48a4921861 9 pricesExtrae09784f75640 wordsExtrae09784f75640 = true := by decide +kernel
def childe09784f75640B := rootsExtrae09784f75640.flatMap (kidsLB 869010675 0x7fffffffffffff 0x820820820820820 8)
def childe09784f75640U := rootsExtrae09784f75640.flatMap (kidsLU 869010675 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
