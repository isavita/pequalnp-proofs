import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra93d357aa19bc : List ℕ := [23, 94208, 6029312, 1074008129, 2148016258, 17184130064, 24697127172]
def pricesExtra93d357aa19bc : List (ℕ × ℕ) := [(22548665685, 8), (7516221895, 8), (7518056896, 8), (23622411670, 7), (5768598, 7), (24702092759, 8), (22554170688, 7), (95703, 8), (1864135, 8), (6124992, 8)]
private theorem sub93d357aa19bc_0 : localRefute wiresExtra93d357aa19bc 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_1 : localRefute wiresExtra93d357aa19bc 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_2 : localRefute wiresExtra93d357aa19bc 7518056896 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_3 : localRefute wiresExtra93d357aa19bc 23622411670 6 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_4 : localRefute wiresExtra93d357aa19bc 5768598 6 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_5 : localRefute wiresExtra93d357aa19bc 24702092759 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_6 : localRefute wiresExtra93d357aa19bc 22554170688 6 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_7 : localRefute wiresExtra93d357aa19bc 95703 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_8 : localRefute wiresExtra93d357aa19bc 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub93d357aa19bc_9 : localRefute wiresExtra93d357aa19bc 6124992 7 1 := verifiedCut (by decide +kernel)
theorem validExtra93d357aa19bc : ∀ p ∈ pricesExtra93d357aa19bc, localRefute wiresExtra93d357aa19bc p.1 (p.2-1) 1 := ball_cons sub93d357aa19bc_0 (ball_cons sub93d357aa19bc_1 (ball_cons sub93d357aa19bc_2 (ball_cons sub93d357aa19bc_3 (ball_cons sub93d357aa19bc_4 (ball_cons sub93d357aa19bc_5 (ball_cons sub93d357aa19bc_6 (ball_cons sub93d357aa19bc_7 (ball_cons sub93d357aa19bc_8 (ball_cons sub93d357aa19bc_9 (ball_nil))))))))))
def wordsExtra93d357aa19bc := inputWords wiresExtra93d357aa19bc 24702186967 1079329989 pricesExtra93d357aa19bc
def rootsExtra93d357aa19bc := initialStates wordsExtra93d357aa19bc 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a38a38e28a2 10
theorem settingsExtra93d357aa19bc : checkInputs wiresExtra93d357aa19bc 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a38a38e28a2 10 pricesExtra93d357aa19bc wordsExtra93d357aa19bc = true := by decide +kernel
def child93d357aa19bcB := rootsExtra93d357aa19bc.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child93d357aa19bcU := rootsExtra93d357aa19bc.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
