import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra0531fc8a978f : List ℕ := [31, 1984, 126976, 532610, 1065220, 4260880, 6391320]
def pricesExtra0531fc8a978f : List (ℕ × ℕ) := [(6553625, 7), (1864128, 7), (3994560, 8), (6656025, 7), (6555225, 7), (7077915, 7), (7722845, 8), (8128479, 8), (7190235, 8), (6125015, 9)]
private theorem sub0531fc8a978f_0 : localRefute wiresExtra0531fc8a978f 6553625 6 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_1 : localRefute wiresExtra0531fc8a978f 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_2 : localRefute wiresExtra0531fc8a978f 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_3 : localRefute wiresExtra0531fc8a978f 6656025 6 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_4 : localRefute wiresExtra0531fc8a978f 6555225 6 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_5 : localRefute wiresExtra0531fc8a978f 7077915 6 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_6 : localRefute wiresExtra0531fc8a978f 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_7 : localRefute wiresExtra0531fc8a978f 8128479 7 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_8 : localRefute wiresExtra0531fc8a978f 7190235 7 1 := verifiedCut (by decide +kernel)
private theorem sub0531fc8a978f_9 : localRefute wiresExtra0531fc8a978f 6125015 8 1 := verifiedCut (by decide +kernel)
theorem validExtra0531fc8a978f : ∀ p ∈ pricesExtra0531fc8a978f, localRefute wiresExtra0531fc8a978f p.1 (p.2-1) 1 := ball_cons sub0531fc8a978f_0 (ball_cons sub0531fc8a978f_1 (ball_cons sub0531fc8a978f_2 (ball_cons sub0531fc8a978f_3 (ball_cons sub0531fc8a978f_4 (ball_cons sub0531fc8a978f_5 (ball_cons sub0531fc8a978f_6 (ball_cons sub0531fc8a978f_7 (ball_cons sub0531fc8a978f_8 (ball_cons sub0531fc8a978f_9 (ball_nil))))))))))
def wordsExtra0531fc8a978f := inputWords wiresExtra0531fc8a978f 8255455 5588165 pricesExtra0531fc8a978f
def rootsExtra0531fc8a978f := initialStates wordsExtra0531fc8a978f 0xfffffffffffffffffffffffff 0x820820820820820 0x8628a28e38e28e3 10
theorem settingsExtra0531fc8a978f : checkInputs wiresExtra0531fc8a978f 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8628a28e38e28e3 10 pricesExtra0531fc8a978f wordsExtra0531fc8a978f = true := by decide +kernel
def child0531fc8a978fB := rootsExtra0531fc8a978f.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child0531fc8a978fU := rootsExtra0531fc8a978f.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
