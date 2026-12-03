import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3e9e1598a31f : List ℕ := [29, 1856, 118784, 67125508, 134251016, 268502032, 486539264]
def pricesExtra3e9e1598a31f : List (ℕ × ℕ) := [(118813, 6), (120640, 6), (352407552, 5), (419534425, 7), (218157901, 7), (20805, 5), (70737, 5), (486541149, 7), (352408917, 7), (486659904, 7)]
private theorem sub3e9e1598a31f_0 : localRefute wiresExtra3e9e1598a31f 118813 5 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_1 : localRefute wiresExtra3e9e1598a31f 120640 5 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_2 : localRefute wiresExtra3e9e1598a31f 352407552 4 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_3 : localRefute wiresExtra3e9e1598a31f 419534425 6 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_4 : localRefute wiresExtra3e9e1598a31f 218157901 6 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_5 : localRefute wiresExtra3e9e1598a31f 20805 4 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_6 : localRefute wiresExtra3e9e1598a31f 70737 4 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_7 : localRefute wiresExtra3e9e1598a31f 486541149 6 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_8 : localRefute wiresExtra3e9e1598a31f 352408917 6 1 := verifiedCut (by decide +kernel)
private theorem sub3e9e1598a31f_9 : localRefute wiresExtra3e9e1598a31f 486659904 6 1 := verifiedCut (by decide +kernel)
theorem validExtra3e9e1598a31f : ∀ p ∈ pricesExtra3e9e1598a31f, localRefute wiresExtra3e9e1598a31f p.1 (p.2-1) 1 := ball_cons sub3e9e1598a31f_0 (ball_cons sub3e9e1598a31f_1 (ball_cons sub3e9e1598a31f_2 (ball_cons sub3e9e1598a31f_3 (ball_cons sub3e9e1598a31f_4 (ball_cons sub3e9e1598a31f_5 (ball_cons sub3e9e1598a31f_6 (ball_cons sub3e9e1598a31f_7 (ball_cons sub3e9e1598a31f_8 (ball_cons sub3e9e1598a31f_9 (ball_nil))))))))))
def wordsExtra3e9e1598a31f := inputWords wiresExtra3e9e1598a31f 486659933 218186821 pricesExtra3e9e1598a31f
def rootsExtra3e9e1598a31f := initialStates wordsExtra3e9e1598a31f 0x7fffffffffffffff 0x820820820820820 0x8a28a49228a48e3 9
theorem settingsExtra3e9e1598a31f : checkInputs wiresExtra3e9e1598a31f 486659933 218186821 268473112 0x7fffffffffffffff 0x820820820820820 0x8a28a49228a48e3 9 pricesExtra3e9e1598a31f wordsExtra3e9e1598a31f = true := by decide +kernel
def child3e9e1598a31fB := rootsExtra3e9e1598a31f.flatMap (kidsLB 486659933 0x7fffffffffffffff 0x820820820820820 8)
def child3e9e1598a31fU := rootsExtra3e9e1598a31f.flatMap (kidsLU 486659933 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
