import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracabbc263b68b : List ℕ := [3520, 225280, 33562754, 67125508, 268502032, 922751041]
def pricesExtracabbc263b68b : List (ℕ × ℕ) := [(855641331, 8), (208050, 8), (855850227, 9), (889412981, 8), (654473703, 8), (922972215, 8), (203889, 7), (216372, 7), (906194358, 9), (228855, 9)]
private theorem subcabbc263b68b_0 : localRefute wiresExtracabbc263b68b 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_1 : localRefute wiresExtracabbc263b68b 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_2 : localRefute wiresExtracabbc263b68b 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_3 : localRefute wiresExtracabbc263b68b 889412981 7 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_4 : localRefute wiresExtracabbc263b68b 654473703 7 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_5 : localRefute wiresExtracabbc263b68b 922972215 7 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_6 : localRefute wiresExtracabbc263b68b 203889 6 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_7 : localRefute wiresExtracabbc263b68b 216372 6 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_8 : localRefute wiresExtracabbc263b68b 906194358 8 1 := verifiedCut (by decide +kernel)
private theorem subcabbc263b68b_9 : localRefute wiresExtracabbc263b68b 228855 8 1 := verifiedCut (by decide +kernel)
theorem validExtracabbc263b68b : ∀ p ∈ pricesExtracabbc263b68b, localRefute wiresExtracabbc263b68b p.1 (p.2-1) 1 := ball_cons subcabbc263b68b_0 (ball_cons subcabbc263b68b_1 (ball_cons subcabbc263b68b_2 (ball_cons subcabbc263b68b_3 (ball_cons subcabbc263b68b_4 (ball_cons subcabbc263b68b_5 (ball_cons subcabbc263b68b_6 (ball_cons subcabbc263b68b_7 (ball_cons subcabbc263b68b_8 (ball_cons subcabbc263b68b_9 (ball_nil))))))))))
def wordsExtracabbc263b68b := inputWords wiresExtracabbc263b68b 922975735 654394597 pricesExtracabbc263b68b
def rootsExtracabbc263b68b := initialStates wordsExtracabbc263b68b 0xffffffffffffffffffffffff 0x820820820820820 0x8618e38a28a18a2 10
theorem settingsExtracabbc263b68b : checkInputs wiresExtracabbc263b68b 922975735 654394597 268581138 0xffffffffffffffffffffffff 0x820820820820820 0x8618e38a28a18a2 10 pricesExtracabbc263b68b wordsExtracabbc263b68b = true := by decide +kernel
def childcabbc263b68bB := rootsExtracabbc263b68b.flatMap (kidsLB 922975735 0xffffffffffffffffffffffff 0x820820820820820 9)
def childcabbc263b68bU := rootsExtracabbc263b68b.flatMap (kidsLU 922975735 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
