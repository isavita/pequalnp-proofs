import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrad2ade4c08ef6 : List ℕ := [118784, 486539264, 4369694720, 8726282240, 17452564480, 31138512896]
def pricesExtrad2ade4c08ef6 : List (ℕ × ℕ) := [(22906490880, 7), (494260224, 7), (31632654336, 7), (31625170944, 8), (22900985856, 7), (13962104832, 5), (26843648000, 5), (27269632000, 7), (289738752, 5), (5368729600, 4)]
private theorem subd2ade4c08ef6_0 : localRefute wiresExtrad2ade4c08ef6 22906490880 6 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_1 : localRefute wiresExtrad2ade4c08ef6 494260224 6 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_2 : localRefute wiresExtrad2ade4c08ef6 31632654336 6 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_3 : localRefute wiresExtrad2ade4c08ef6 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_4 : localRefute wiresExtrad2ade4c08ef6 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_5 : localRefute wiresExtrad2ade4c08ef6 13962104832 4 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_6 : localRefute wiresExtrad2ade4c08ef6 26843648000 4 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_7 : localRefute wiresExtrad2ade4c08ef6 27269632000 6 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_8 : localRefute wiresExtrad2ade4c08ef6 289738752 4 1 := verifiedCut (by decide +kernel)
private theorem subd2ade4c08ef6_9 : localRefute wiresExtrad2ade4c08ef6 5368729600 3 1 := verifiedCut (by decide +kernel)
theorem validExtrad2ade4c08ef6 : ∀ p ∈ pricesExtrad2ade4c08ef6, localRefute wiresExtrad2ade4c08ef6 p.1 (p.2-1) 1 := ball_cons subd2ade4c08ef6_0 (ball_cons subd2ade4c08ef6_1 (ball_cons subd2ade4c08ef6_2 (ball_cons subd2ade4c08ef6_3 (ball_cons subd2ade4c08ef6_4 (ball_cons subd2ade4c08ef6_5 (ball_cons subd2ade4c08ef6_6 (ball_cons subd2ade4c08ef6_7 (ball_cons subd2ade4c08ef6_8 (ball_cons subd2ade4c08ef6_9 (ball_nil))))))))))
def wordsExtrad2ade4c08ef6 := inputWords wiresExtrad2ade4c08ef6 31632773120 1297432576 pricesExtrad2ade4c08ef6
def rootsExtrad2ade4c08ef6 := initialStates wordsExtrad2ade4c08ef6 0x7fffffffffffffff 0x820820820820820 0x9648a49228628a2 9
theorem settingsExtrad2ade4c08ef6 : checkInputs wiresExtrad2ade4c08ef6 31632773120 1297432576 30335340544 0x7fffffffffffffff 0x820820820820820 0x9648a49228628a2 9 pricesExtrad2ade4c08ef6 wordsExtrad2ade4c08ef6 = true := by decide +kernel
def childd2ade4c08ef6B := rootsExtrad2ade4c08ef6.flatMap (kidsLB 31632773120 0x7fffffffffffffff 0x820820820820820 8)
def childd2ade4c08ef6U := rootsExtrad2ade4c08ef6.flatMap (kidsLU 31632773120 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
