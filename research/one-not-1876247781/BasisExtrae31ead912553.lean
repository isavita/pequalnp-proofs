import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae31ead912553 : List ℕ := [3392, 217088, 1073745985, 17179935760, 21474919700, 56908316672]
def pricesExtrae31ead912553 : List (ℕ × ℕ) := [(216372, 7), (220533, 8), (55834791220, 8), (39728599077, 6), (21474837780, 5), (52613553265, 8), (22548665685, 8), (83220, 5), (153957, 6), (56908533813, 7)]
private theorem sube31ead912553_0 : localRefute wiresExtrae31ead912553 216372 6 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_1 : localRefute wiresExtrae31ead912553 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_2 : localRefute wiresExtrae31ead912553 55834791220 7 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_3 : localRefute wiresExtrae31ead912553 39728599077 5 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_4 : localRefute wiresExtrae31ead912553 21474837780 4 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_5 : localRefute wiresExtrae31ead912553 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_6 : localRefute wiresExtrae31ead912553 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_7 : localRefute wiresExtrae31ead912553 83220 4 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_8 : localRefute wiresExtrae31ead912553 153957 5 1 := verifiedCut (by decide +kernel)
private theorem sube31ead912553_9 : localRefute wiresExtrae31ead912553 56908533813 6 1 := verifiedCut (by decide +kernel)
theorem validExtrae31ead912553 : ∀ p ∈ pricesExtrae31ead912553, localRefute wiresExtrae31ead912553 p.1 (p.2-1) 1 := ball_cons sube31ead912553_0 (ball_cons sube31ead912553_1 (ball_cons sube31ead912553_2 (ball_cons sube31ead912553_3 (ball_cons sube31ead912553_4 (ball_cons sube31ead912553_5 (ball_cons sube31ead912553_6 (ball_cons sube31ead912553_7 (ball_cons sube31ead912553_8 (ball_cons sube31ead912553_9 (ball_nil))))))))))
def wordsExtrae31ead912553 := inputWords wiresExtrae31ead912553 56908537205 1073824869 pricesExtrae31ead912553
def rootsExtrae31ead912553 := initialStates wordsExtrae31ead912553 0xffffffffffffffff 0x820820820820820 0x8a39218648e1862 9
theorem settingsExtrae31ead912553 : checkInputs wiresExtrae31ead912553 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 0x8a39218648e1862 9 pricesExtrae31ead912553 wordsExtrae31ead912553 = true := by decide +kernel
def childe31ead912553B := rootsExtrae31ead912553.flatMap (kidsLB 56908537205 0xffffffffffffffff 0x820820820820820 8)
def childe31ead912553U := rootsExtrae31ead912553.flatMap (kidsLU 56908537205 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
