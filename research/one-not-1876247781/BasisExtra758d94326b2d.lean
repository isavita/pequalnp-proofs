import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra758d94326b2d : List ℕ := [51, 13369344, 34078850, 272630800, 855900225]
def pricesExtra758d94326b2d : List (ℕ × ℕ) := [(855641331, 8), (869010624, 8), (13110450, 8), (838864050, 8), (851971250, 8), (13372659, 8), (596379875, 6), (834931825, 6), (822086720, 4), (2275, 5)]
private theorem sub758d94326b2d_0 : localRefute wiresExtra758d94326b2d 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_1 : localRefute wiresExtra758d94326b2d 869010624 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_2 : localRefute wiresExtra758d94326b2d 13110450 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_3 : localRefute wiresExtra758d94326b2d 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_4 : localRefute wiresExtra758d94326b2d 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_5 : localRefute wiresExtra758d94326b2d 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_6 : localRefute wiresExtra758d94326b2d 596379875 5 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_7 : localRefute wiresExtra758d94326b2d 834931825 5 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_8 : localRefute wiresExtra758d94326b2d 822086720 3 1 := verifiedCut (by decide +kernel)
private theorem sub758d94326b2d_9 : localRefute wiresExtra758d94326b2d 2275 4 1 := verifiedCut (by decide +kernel)
theorem validExtra758d94326b2d : ∀ p ∈ pricesExtra758d94326b2d, localRefute wiresExtra758d94326b2d p.1 (p.2-1) 1 := ball_cons sub758d94326b2d_0 (ball_cons sub758d94326b2d_1 (ball_cons sub758d94326b2d_2 (ball_cons sub758d94326b2d_3 (ball_cons sub758d94326b2d_4 (ball_cons sub758d94326b2d_5 (ball_cons sub758d94326b2d_6 (ball_cons sub758d94326b2d_7 (ball_cons sub758d94326b2d_8 (ball_cons sub758d94326b2d_9 (ball_nil))))))))))
def wordsExtra758d94326b2d := inputWords wiresExtra758d94326b2d 869010675 600048865 pricesExtra758d94326b2d
def rootsExtra758d94326b2d := initialStates wordsExtra758d94326b2d 0x7fffffffffffff 0x820820820820820 0x9258e3861861861 9
theorem settingsExtra758d94326b2d : checkInputs wiresExtra758d94326b2d 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 0x9258e3861861861 9 pricesExtra758d94326b2d wordsExtra758d94326b2d = true := by decide +kernel
def child758d94326b2dB := rootsExtra758d94326b2d.flatMap (kidsLB 869010675 0x7fffffffffffff 0x820820820820820 8)
def child758d94326b2dU := rootsExtra758d94326b2d.flatMap (kidsLU 869010675 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
