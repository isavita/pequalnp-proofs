import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae3296f186f8d : List ℕ := [31, 266305, 532610, 1065220, 2224648, 4260880, 8126464]
def pricesExtrae3296f186f8d : List (ℕ × ℕ) := [(120669, 8), (3994560, 7), (7989150, 8), (29127, 7), (5768598, 7), (91542, 7), (7722845, 8), (6124992, 8), (3994575, 8), (124830, 7)]
private theorem sube3296f186f8d_0 : localRefute wiresExtrae3296f186f8d 120669 7 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_1 : localRefute wiresExtrae3296f186f8d 3994560 6 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_2 : localRefute wiresExtrae3296f186f8d 7989150 7 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_3 : localRefute wiresExtrae3296f186f8d 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_4 : localRefute wiresExtrae3296f186f8d 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_5 : localRefute wiresExtrae3296f186f8d 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_6 : localRefute wiresExtrae3296f186f8d 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_7 : localRefute wiresExtrae3296f186f8d 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_8 : localRefute wiresExtrae3296f186f8d 3994575 7 1 := verifiedCut (by decide +kernel)
private theorem sube3296f186f8d_9 : localRefute wiresExtrae3296f186f8d 124830 6 1 := verifiedCut (by decide +kernel)
theorem validExtrae3296f186f8d : ∀ p ∈ pricesExtrae3296f186f8d, localRefute wiresExtrae3296f186f8d p.1 (p.2-1) 1 := ball_cons sube3296f186f8d_0 (ball_cons sube3296f186f8d_1 (ball_cons sube3296f186f8d_2 (ball_cons sube3296f186f8d_3 (ball_cons sube3296f186f8d_4 (ball_cons sube3296f186f8d_5 (ball_cons sube3296f186f8d_6 (ball_cons sube3296f186f8d_7 (ball_cons sube3296f186f8d_8 (ball_cons sube3296f186f8d_9 (ball_nil))))))))))
def wordsExtrae3296f186f8d := inputWords wiresExtrae3296f186f8d 8255455 5588165 pricesExtrae3296f186f8d
def rootsExtrae3296f186f8d := initialStates wordsExtrae3296f186f8d 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28e38e28e2 10
theorem settingsExtrae3296f186f8d : checkInputs wiresExtrae3296f186f8d 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28e38e28e2 10 pricesExtrae3296f186f8d wordsExtrae3296f186f8d = true := by decide +kernel
def childe3296f186f8dB := rootsExtrae3296f186f8d.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childe3296f186f8dU := rootsExtrae3296f186f8d.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
