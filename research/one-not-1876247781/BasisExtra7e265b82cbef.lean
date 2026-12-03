import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7e265b82cbef : List ℕ := [15, 61440, 1073745985, 2147491970, 16106160648]
def pricesExtra7e265b82cbef : List (ℕ × ℕ) := [(16106189760, 8), (29127, 8), (13958697805, 7), (7516221888, 7), (62415, 8), (7516221895, 8), (15032386446, 5), (54080, 5), (390, 4), (975, 6)]
private theorem sub7e265b82cbef_0 : localRefute wiresExtra7e265b82cbef 16106189760 7 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_1 : localRefute wiresExtra7e265b82cbef 29127 7 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_2 : localRefute wiresExtra7e265b82cbef 13958697805 6 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_3 : localRefute wiresExtra7e265b82cbef 7516221888 6 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_4 : localRefute wiresExtra7e265b82cbef 62415 7 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_5 : localRefute wiresExtra7e265b82cbef 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_6 : localRefute wiresExtra7e265b82cbef 15032386446 4 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_7 : localRefute wiresExtra7e265b82cbef 54080 4 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_8 : localRefute wiresExtra7e265b82cbef 390 3 1 := verifiedCut (by decide +kernel)
private theorem sub7e265b82cbef_9 : localRefute wiresExtra7e265b82cbef 975 5 1 := verifiedCut (by decide +kernel)
theorem validExtra7e265b82cbef : ∀ p ∈ pricesExtra7e265b82cbef, localRefute wiresExtra7e265b82cbef p.1 (p.2-1) 1 := ball_cons sub7e265b82cbef_0 (ball_cons sub7e265b82cbef_1 (ball_cons sub7e265b82cbef_2 (ball_cons sub7e265b82cbef_3 (ball_cons sub7e265b82cbef_4 (ball_cons sub7e265b82cbef_5 (ball_cons sub7e265b82cbef_6 (ball_cons sub7e265b82cbef_7 (ball_cons sub7e265b82cbef_8 (ball_cons sub7e265b82cbef_9 (ball_nil))))))))))
def wordsExtra7e265b82cbef := inputWords wiresExtra7e265b82cbef 16106189775 1073758405 pricesExtra7e265b82cbef
def rootsExtra7e265b82cbef := initialStates wordsExtra7e265b82cbef 0xfffffffffffffff 0x820820820820820 0x8e59248618a2861 9
theorem settingsExtra7e265b82cbef : checkInputs wiresExtra7e265b82cbef 16106189775 1073758405 15032431370 0xfffffffffffffff 0x820820820820820 0x8e59248618a2861 9 pricesExtra7e265b82cbef wordsExtra7e265b82cbef = true := by decide +kernel
def child7e265b82cbefB := rootsExtra7e265b82cbef.flatMap (kidsLB 16106189775 0xfffffffffffffff 0x820820820820820 8)
def child7e265b82cbefU := rootsExtra7e265b82cbef.flatMap (kidsLU 16106189775 0xfffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
