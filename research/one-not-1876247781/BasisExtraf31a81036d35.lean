import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf31a81036d35 : List ℕ := [23, 1472, 94208, 1079775297, 2148016258, 17184130064]
def pricesExtraf31a81036d35 : List (ℕ × ℕ) := [(7518056896, 7), (22554169365, 7), (24702092759, 8), (24696157655, 9), (23628178838, 9), (6124992, 8), (24702186944, 8), (24696157632, 8), (24702185495, 8), (7516221895, 8)]
private theorem subf31a81036d35_0 : localRefute wiresExtraf31a81036d35 7518056896 6 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_1 : localRefute wiresExtraf31a81036d35 22554169365 6 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_2 : localRefute wiresExtraf31a81036d35 24702092759 7 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_3 : localRefute wiresExtraf31a81036d35 24696157655 8 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_4 : localRefute wiresExtraf31a81036d35 23628178838 8 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_5 : localRefute wiresExtraf31a81036d35 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_6 : localRefute wiresExtraf31a81036d35 24702186944 7 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_7 : localRefute wiresExtraf31a81036d35 24696157632 7 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_8 : localRefute wiresExtraf31a81036d35 24702185495 7 1 := verifiedCut (by decide +kernel)
private theorem subf31a81036d35_9 : localRefute wiresExtraf31a81036d35 7516221895 7 1 := verifiedCut (by decide +kernel)
theorem validExtraf31a81036d35 : ∀ p ∈ pricesExtraf31a81036d35, localRefute wiresExtraf31a81036d35 p.1 (p.2-1) 1 := ball_cons subf31a81036d35_0 (ball_cons subf31a81036d35_1 (ball_cons subf31a81036d35_2 (ball_cons subf31a81036d35_3 (ball_cons subf31a81036d35_4 (ball_cons subf31a81036d35_5 (ball_cons subf31a81036d35_6 (ball_cons subf31a81036d35_7 (ball_cons subf31a81036d35_8 (ball_cons subf31a81036d35_9 (ball_nil))))))))))
def wordsExtraf31a81036d35 := inputWords wiresExtraf31a81036d35 24702186967 1079329989 pricesExtraf31a81036d35
def rootsExtraf31a81036d35 := initialStates wordsExtraf31a81036d35 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a18628e3 10
theorem settingsExtraf31a81036d35 : checkInputs wiresExtraf31a81036d35 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a18628e3 10 pricesExtraf31a81036d35 wordsExtraf31a81036d35 = true := by decide +kernel
def childf31a81036d35B := rootsExtraf31a81036d35.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childf31a81036d35U := rootsExtraf31a81036d35.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
