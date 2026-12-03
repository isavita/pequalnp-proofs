import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra898c9cba82e7 : List ℕ := [13369344, 17039475, 34078850, 272630800, 855638016]
def pricesExtra898c9cba82e7 : List (ℕ × ℕ) := [(13372659, 8), (855641331, 8), (13110450, 8), (838864050, 8), (851971250, 8), (596379840, 6), (834931825, 6), (2275, 4), (817892352, 5), (3120, 4)]
private theorem sub898c9cba82e7_0 : localRefute wiresExtra898c9cba82e7 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_1 : localRefute wiresExtra898c9cba82e7 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_2 : localRefute wiresExtra898c9cba82e7 13110450 7 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_3 : localRefute wiresExtra898c9cba82e7 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_4 : localRefute wiresExtra898c9cba82e7 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_5 : localRefute wiresExtra898c9cba82e7 596379840 5 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_6 : localRefute wiresExtra898c9cba82e7 834931825 5 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_7 : localRefute wiresExtra898c9cba82e7 2275 3 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_8 : localRefute wiresExtra898c9cba82e7 817892352 4 1 := verifiedCut (by decide +kernel)
private theorem sub898c9cba82e7_9 : localRefute wiresExtra898c9cba82e7 3120 3 1 := verifiedCut (by decide +kernel)
theorem validExtra898c9cba82e7 : ∀ p ∈ pricesExtra898c9cba82e7, localRefute wiresExtra898c9cba82e7 p.1 (p.2-1) 1 := ball_cons sub898c9cba82e7_0 (ball_cons sub898c9cba82e7_1 (ball_cons sub898c9cba82e7_2 (ball_cons sub898c9cba82e7_3 (ball_cons sub898c9cba82e7_4 (ball_cons sub898c9cba82e7_5 (ball_cons sub898c9cba82e7_6 (ball_cons sub898c9cba82e7_7 (ball_cons sub898c9cba82e7_8 (ball_cons sub898c9cba82e7_9 (ball_nil))))))))))
def wordsExtra898c9cba82e7 := inputWords wiresExtra898c9cba82e7 869010675 600048865 pricesExtra898c9cba82e7
def rootsExtra898c9cba82e7 := initialStates wordsExtra898c9cba82e7 0x7fffffffffffff 0x820820820820820 0x9649638e1861861 9
theorem settingsExtra898c9cba82e7 : checkInputs wiresExtra898c9cba82e7 869010675 600048865 268961810 0x7fffffffffffff 0x820820820820820 0x9649638e1861861 9 pricesExtra898c9cba82e7 wordsExtra898c9cba82e7 = true := by decide +kernel
def child898c9cba82e7B := rootsExtra898c9cba82e7.flatMap (kidsLB 869010675 0x7fffffffffffff 0x820820820820820 8)
def child898c9cba82e7U := rootsExtra898c9cba82e7.flatMap (kidsLU 869010675 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
