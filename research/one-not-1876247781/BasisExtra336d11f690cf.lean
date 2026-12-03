import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra336d11f690cf : List ℕ := [23, 94208, 1079775297, 2148016258, 4296032516, 17184130064, 24696061952]
def pricesExtra336d11f690cf : List (ℕ × ℕ) := [(1864128, 7), (7518056896, 8), (1864135, 8), (6124992, 8), (91542, 7), (24702092759, 8), (22554170709, 8), (20406154451, 8), (5768598, 7), (7516221895, 8)]
private theorem sub336d11f690cf_0 : localRefute wiresExtra336d11f690cf 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_1 : localRefute wiresExtra336d11f690cf 7518056896 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_2 : localRefute wiresExtra336d11f690cf 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_3 : localRefute wiresExtra336d11f690cf 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_4 : localRefute wiresExtra336d11f690cf 91542 6 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_5 : localRefute wiresExtra336d11f690cf 24702092759 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_6 : localRefute wiresExtra336d11f690cf 22554170709 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_7 : localRefute wiresExtra336d11f690cf 20406154451 7 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_8 : localRefute wiresExtra336d11f690cf 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem sub336d11f690cf_9 : localRefute wiresExtra336d11f690cf 7516221895 7 1 := verifiedCut (by decide +kernel)
theorem validExtra336d11f690cf : ∀ p ∈ pricesExtra336d11f690cf, localRefute wiresExtra336d11f690cf p.1 (p.2-1) 1 := ball_cons sub336d11f690cf_0 (ball_cons sub336d11f690cf_1 (ball_cons sub336d11f690cf_2 (ball_cons sub336d11f690cf_3 (ball_cons sub336d11f690cf_4 (ball_cons sub336d11f690cf_5 (ball_cons sub336d11f690cf_6 (ball_cons sub336d11f690cf_7 (ball_cons sub336d11f690cf_8 (ball_cons sub336d11f690cf_9 (ball_nil))))))))))
def wordsExtra336d11f690cf := inputWords wiresExtra336d11f690cf 24702186967 1079329989 pricesExtra336d11f690cf
def rootsExtra336d11f690cf := initialStates wordsExtra336d11f690cf 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28a38a28a3 10
theorem settingsExtra336d11f690cf : checkInputs wiresExtra336d11f690cf 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28a38a28a3 10 pricesExtra336d11f690cf wordsExtra336d11f690cf = true := by decide +kernel
def child336d11f690cfB := rootsExtra336d11f690cf.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child336d11f690cfU := rootsExtra336d11f690cf.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
