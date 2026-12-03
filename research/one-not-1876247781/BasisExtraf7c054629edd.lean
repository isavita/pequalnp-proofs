import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf7c054629edd : List ℕ := [51, 208896, 266305, 532610, 4260880, 13435920]
def pricesExtraf7c054629edd : List (ℕ × ℕ) := [(13110450, 7), (13315250, 8), (13372659, 8), (145635, 6), (9320640, 6), (2210, 4), (9054370, 6), (8915072, 4), (9320675, 7), (9177315, 6)]
private theorem subf7c054629edd_0 : localRefute wiresExtraf7c054629edd 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_1 : localRefute wiresExtraf7c054629edd 13315250 7 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_2 : localRefute wiresExtraf7c054629edd 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_3 : localRefute wiresExtraf7c054629edd 145635 5 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_4 : localRefute wiresExtraf7c054629edd 9320640 5 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_5 : localRefute wiresExtraf7c054629edd 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_6 : localRefute wiresExtraf7c054629edd 9054370 5 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_7 : localRefute wiresExtraf7c054629edd 8915072 3 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_8 : localRefute wiresExtraf7c054629edd 9320675 6 1 := verifiedCut (by decide +kernel)
private theorem subf7c054629edd_9 : localRefute wiresExtraf7c054629edd 9177315 5 1 := verifiedCut (by decide +kernel)
theorem validExtraf7c054629edd : ∀ p ∈ pricesExtraf7c054629edd, localRefute wiresExtraf7c054629edd p.1 (p.2-1) 1 := ball_cons subf7c054629edd_0 (ball_cons subf7c054629edd_1 (ball_cons subf7c054629edd_2 (ball_cons subf7c054629edd_3 (ball_cons subf7c054629edd_4 (ball_cons subf7c054629edd_5 (ball_cons subf7c054629edd_6 (ball_cons subf7c054629edd_7 (ball_cons subf7c054629edd_8 (ball_cons subf7c054629edd_9 (ball_nil))))))))))
def wordsExtraf7c054629edd := inputWords wiresExtraf7c054629edd 13581555 12911841 pricesExtraf7c054629edd
def rootsExtraf7c054629edd := initialStates wordsExtraf7c054629edd 0x7fffffffffffffff 0x820820820820820 0x8e29639638e1862 9
theorem settingsExtraf7c054629edd : checkInputs wiresExtraf7c054629edd 13581555 12911841 669714 0x7fffffffffffffff 0x820820820820820 0x8e29639638e1862 9 pricesExtraf7c054629edd wordsExtraf7c054629edd = true := by decide +kernel
def childf7c054629eddB := rootsExtraf7c054629edd.flatMap (kidsLB 13581555 0x7fffffffffffffff 0x820820820820820 8)
def childf7c054629eddU := rootsExtraf7c054629edd.flatMap (kidsLU 13581555 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
