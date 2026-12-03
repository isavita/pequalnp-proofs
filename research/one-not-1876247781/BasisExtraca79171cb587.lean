import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraca79171cb587 : List ℕ := [1344, 86016, 67125504, 268502016, 352388096]
def pricesExtraca79171cb587 : List (ℕ × ℕ) := [(20800, 4), (352322880, 5), (83906880, 5), (285282304, 3), (285283392, 4), (352407552, 4), (87360, 5), (83886400, 2), (285213760, 2), (335627520, 3)]
private theorem subca79171cb587_0 : localRefute wiresExtraca79171cb587 20800 3 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_1 : localRefute wiresExtraca79171cb587 352322880 4 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_2 : localRefute wiresExtraca79171cb587 83906880 4 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_3 : localRefute wiresExtraca79171cb587 285282304 2 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_4 : localRefute wiresExtraca79171cb587 285283392 3 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_5 : localRefute wiresExtraca79171cb587 352407552 3 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_6 : localRefute wiresExtraca79171cb587 87360 4 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_7 : localRefute wiresExtraca79171cb587 83886400 1 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_8 : localRefute wiresExtraca79171cb587 285213760 1 1 := verifiedCut (by decide +kernel)
private theorem subca79171cb587_9 : localRefute wiresExtraca79171cb587 335627520 2 1 := verifiedCut (by decide +kernel)
theorem validExtraca79171cb587 : ∀ p ∈ pricesExtraca79171cb587, localRefute wiresExtraca79171cb587 p.1 (p.2-1) 1 := ball_cons subca79171cb587_0 (ball_cons subca79171cb587_1 (ball_cons subca79171cb587_2 (ball_cons subca79171cb587_3 (ball_cons subca79171cb587_4 (ball_cons subca79171cb587_5 (ball_cons subca79171cb587_6 (ball_cons subca79171cb587_7 (ball_cons subca79171cb587_8 (ball_cons subca79171cb587_9 (ball_nil))))))))))
def wordsExtraca79171cb587 := inputWords wiresExtraca79171cb587 352408896 83969088 pricesExtraca79171cb587
def rootsExtraca79171cb587 := initialStates wordsExtraca79171cb587 0x3ffff 0x820820820820820 0x9259628e39228a3 7
theorem settingsExtraca79171cb587 : checkInputs wiresExtraca79171cb587 352408896 83969088 268439808 0x3ffff 0x820820820820820 0x9259628e39228a3 7 pricesExtraca79171cb587 wordsExtraca79171cb587 = true := by decide +kernel
def childca79171cb587B := rootsExtraca79171cb587.flatMap (kidsLB 352408896 0x3ffff 0x820820820820820 6)
def childca79171cb587U := rootsExtraca79171cb587.flatMap (kidsLU 352408896 0x3ffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
