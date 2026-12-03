import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra13774293d836 : List ℕ := [31, 126976, 266305, 532610, 1065220, 4260880, 6391320, 8126464]
def pricesExtra13774293d836 : List (ℕ × ℕ) := [(29127, 7), (124830, 8), (7866270, 8), (1864128, 7), (120669, 8), (1864135, 8), (1573254, 5), (8255424, 8), (112347, 7), (20800, 4)]
private theorem sub13774293d836_0 : localRefute wiresExtra13774293d836 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_1 : localRefute wiresExtra13774293d836 124830 7 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_2 : localRefute wiresExtra13774293d836 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_3 : localRefute wiresExtra13774293d836 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_4 : localRefute wiresExtra13774293d836 120669 7 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_5 : localRefute wiresExtra13774293d836 1864135 7 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_6 : localRefute wiresExtra13774293d836 1573254 4 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_7 : localRefute wiresExtra13774293d836 8255424 7 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_8 : localRefute wiresExtra13774293d836 112347 6 1 := verifiedCut (by decide +kernel)
private theorem sub13774293d836_9 : localRefute wiresExtra13774293d836 20800 3 1 := verifiedCut (by decide +kernel)
theorem validExtra13774293d836 : ∀ p ∈ pricesExtra13774293d836, localRefute wiresExtra13774293d836 p.1 (p.2-1) 1 := ball_cons sub13774293d836_0 (ball_cons sub13774293d836_1 (ball_cons sub13774293d836_2 (ball_cons sub13774293d836_3 (ball_cons sub13774293d836_4 (ball_cons sub13774293d836_5 (ball_cons sub13774293d836_6 (ball_cons sub13774293d836_7 (ball_cons sub13774293d836_8 (ball_cons sub13774293d836_9 (ball_nil))))))))))
def wordsExtra13774293d836 := inputWords wiresExtra13774293d836 8255455 5588165 pricesExtra13774293d836
def rootsExtra13774293d836 := initialStates wordsExtra13774293d836 0xfffffffffffffffffffffffff 0x820820820820820 0x9a38a58a28e28a3 10
theorem settingsExtra13774293d836 : checkInputs wiresExtra13774293d836 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x9a38a58a28e28a3 10 pricesExtra13774293d836 wordsExtra13774293d836 = true := by decide +kernel
def child13774293d836B := rootsExtra13774293d836.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child13774293d836U := rootsExtra13774293d836.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
