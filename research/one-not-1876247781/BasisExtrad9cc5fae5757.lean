import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad9cc5fae5757 : List ℕ := [51, 855638016, 1090523201, 2181046402, 17448371216, 34896820256, 54760833024]
def pricesExtrad9cc5fae5757 : List (ℕ × ℕ) := [(839068850, 8), (203889, 6), (53435636800, 7), (54761045235, 8), (54526160000, 7), (54525955250, 8), (855641331, 8), (855850227, 8), (55616683200, 8), (822287424, 6)]
private theorem subd9cc5fae5757_0 : localRefute wiresExtrad9cc5fae5757 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_1 : localRefute wiresExtrad9cc5fae5757 203889 5 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_2 : localRefute wiresExtrad9cc5fae5757 53435636800 6 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_3 : localRefute wiresExtrad9cc5fae5757 54761045235 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_4 : localRefute wiresExtrad9cc5fae5757 54526160000 6 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_5 : localRefute wiresExtrad9cc5fae5757 54525955250 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_6 : localRefute wiresExtrad9cc5fae5757 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_7 : localRefute wiresExtrad9cc5fae5757 855850227 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_8 : localRefute wiresExtrad9cc5fae5757 55616683200 7 1 := verifiedCut (by decide +kernel)
private theorem subd9cc5fae5757_9 : localRefute wiresExtrad9cc5fae5757 822287424 5 1 := verifiedCut (by decide +kernel)
theorem validExtrad9cc5fae5757 : ∀ p ∈ pricesExtrad9cc5fae5757, localRefute wiresExtrad9cc5fae5757 p.1 (p.2-1) 1 := ball_cons subd9cc5fae5757_0 (ball_cons subd9cc5fae5757_1 (ball_cons subd9cc5fae5757_2 (ball_cons subd9cc5fae5757_3 (ball_cons subd9cc5fae5757_4 (ball_cons subd9cc5fae5757_5 (ball_cons subd9cc5fae5757_6 (ball_cons subd9cc5fae5757_7 (ball_cons subd9cc5fae5757_8 (ball_cons subd9cc5fae5757_9 (ball_nil))))))))))
def wordsExtrad9cc5fae5757 := inputWords wiresExtrad9cc5fae5757 55616683251 1661011169 pricesExtrad9cc5fae5757
def rootsExtrad9cc5fae5757 := initialStates wordsExtrad9cc5fae5757 0xfffffffffffffffffffffffff 0x820820820820820 0x9228a28a38a3922 10
theorem settingsExtrad9cc5fae5757 : checkInputs wiresExtrad9cc5fae5757 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x9228a28a38a3922 10 pricesExtrad9cc5fae5757 wordsExtrad9cc5fae5757 = true := by decide +kernel
def childd9cc5fae5757B := rootsExtrad9cc5fae5757.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childd9cc5fae5757U := rootsExtrad9cc5fae5757.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
