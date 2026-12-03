import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra436c3ca9ead4 : List ℕ := [1984, 126976, 127007, 266305, 532610, 1065220, 4260880]
def pricesExtra436c3ca9ead4 : List (ℕ × ℕ) := [(6656025, 7), (7722845, 9), (7866270, 8), (7720989, 8), (7190235, 8), (3994560, 8), (7989150, 8), (7456540, 7), (7604061, 7), (8128479, 8)]
private theorem sub436c3ca9ead4_0 : localRefute wiresExtra436c3ca9ead4 6656025 6 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_1 : localRefute wiresExtra436c3ca9ead4 7722845 8 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_2 : localRefute wiresExtra436c3ca9ead4 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_3 : localRefute wiresExtra436c3ca9ead4 7720989 7 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_4 : localRefute wiresExtra436c3ca9ead4 7190235 7 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_5 : localRefute wiresExtra436c3ca9ead4 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_6 : localRefute wiresExtra436c3ca9ead4 7989150 7 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_7 : localRefute wiresExtra436c3ca9ead4 7456540 6 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_8 : localRefute wiresExtra436c3ca9ead4 7604061 6 1 := verifiedCut (by decide +kernel)
private theorem sub436c3ca9ead4_9 : localRefute wiresExtra436c3ca9ead4 8128479 7 1 := verifiedCut (by decide +kernel)
theorem validExtra436c3ca9ead4 : ∀ p ∈ pricesExtra436c3ca9ead4, localRefute wiresExtra436c3ca9ead4 p.1 (p.2-1) 1 := ball_cons sub436c3ca9ead4_0 (ball_cons sub436c3ca9ead4_1 (ball_cons sub436c3ca9ead4_2 (ball_cons sub436c3ca9ead4_3 (ball_cons sub436c3ca9ead4_4 (ball_cons sub436c3ca9ead4_5 (ball_cons sub436c3ca9ead4_6 (ball_cons sub436c3ca9ead4_7 (ball_cons sub436c3ca9ead4_8 (ball_cons sub436c3ca9ead4_9 (ball_nil))))))))))
def wordsExtra436c3ca9ead4 := inputWords wiresExtra436c3ca9ead4 8255455 5588165 pricesExtra436c3ca9ead4
def rootsExtra436c3ca9ead4 := initialStates wordsExtra436c3ca9ead4 0xfffffffffffffffffffffffff 0x820820820820820 0x8a38e28a28a2863 10
theorem settingsExtra436c3ca9ead4 : checkInputs wiresExtra436c3ca9ead4 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8a38e28a28a2863 10 pricesExtra436c3ca9ead4 wordsExtra436c3ca9ead4 = true := by decide +kernel
def child436c3ca9ead4B := rootsExtra436c3ca9ead4.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child436c3ca9ead4U := rootsExtra436c3ca9ead4.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
