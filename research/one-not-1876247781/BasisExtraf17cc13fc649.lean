import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf17cc13fc649 : List ℕ := [23, 94208, 2147493314, 4294983940, 17179935760, 24696061952]
def pricesExtraf17cc13fc649 : List (ℕ × ℕ) := [(24696157632, 8), (95703, 8), (7516221895, 8), (22548664341, 7), (20401173715, 7), (24696063447, 7), (79059, 6), (20401173696, 6), (7516221888, 6), (29127, 6)]
private theorem subf17cc13fc649_0 : localRefute wiresExtraf17cc13fc649 24696157632 7 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_1 : localRefute wiresExtraf17cc13fc649 95703 7 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_2 : localRefute wiresExtraf17cc13fc649 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_3 : localRefute wiresExtraf17cc13fc649 22548664341 6 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_4 : localRefute wiresExtraf17cc13fc649 20401173715 6 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_5 : localRefute wiresExtraf17cc13fc649 24696063447 6 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_6 : localRefute wiresExtraf17cc13fc649 79059 5 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_7 : localRefute wiresExtraf17cc13fc649 20401173696 5 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_8 : localRefute wiresExtraf17cc13fc649 7516221888 5 1 := verifiedCut (by decide +kernel)
private theorem subf17cc13fc649_9 : localRefute wiresExtraf17cc13fc649 29127 5 1 := verifiedCut (by decide +kernel)
theorem validExtraf17cc13fc649 : ∀ p ∈ pricesExtraf17cc13fc649, localRefute wiresExtraf17cc13fc649 p.1 (p.2-1) 1 := ball_cons subf17cc13fc649_0 (ball_cons subf17cc13fc649_1 (ball_cons subf17cc13fc649_2 (ball_cons subf17cc13fc649_3 (ball_cons subf17cc13fc649_4 (ball_cons subf17cc13fc649_5 (ball_cons subf17cc13fc649_6 (ball_cons subf17cc13fc649_7 (ball_cons subf17cc13fc649_8 (ball_cons subf17cc13fc649_9 (ball_nil))))))))))
def wordsExtraf17cc13fc649 := inputWords wiresExtraf17cc13fc649 24696157655 1073824965 pricesExtraf17cc13fc649
def rootsExtraf17cc13fc649 := initialStates wordsExtraf17cc13fc649 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9
theorem settingsExtraf17cc13fc649 : checkInputs wiresExtraf17cc13fc649 24696157655 1073824965 23622332690 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9 pricesExtraf17cc13fc649 wordsExtraf17cc13fc649 = true := by decide +kernel
def childf17cc13fc649B := rootsExtraf17cc13fc649.flatMap (kidsLB 24696157655 0xffffffffffffffff 0x820820820820820 8)
def childf17cc13fc649U := rootsExtraf17cc13fc649.flatMap (kidsLU 24696157655 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
