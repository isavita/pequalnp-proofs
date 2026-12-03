import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra98dec1fdaeda : List ℕ := [3392, 217088, 4294983940, 17179935760, 34359871541, 56908316672]
def pricesExtra98dec1fdaeda : List (ℕ × ℕ) := [(56908533813, 8), (220533, 8), (52613553265, 8), (22548665664, 7), (39728601445, 7), (56908320117, 7), (153957, 6), (39728599077, 6), (52613550129, 6), (203889, 6)]
private theorem sub98dec1fdaeda_0 : localRefute wiresExtra98dec1fdaeda 56908533813 7 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_1 : localRefute wiresExtra98dec1fdaeda 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_2 : localRefute wiresExtra98dec1fdaeda 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_3 : localRefute wiresExtra98dec1fdaeda 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_4 : localRefute wiresExtra98dec1fdaeda 39728601445 6 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_5 : localRefute wiresExtra98dec1fdaeda 56908320117 6 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_6 : localRefute wiresExtra98dec1fdaeda 153957 5 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_7 : localRefute wiresExtra98dec1fdaeda 39728599077 5 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_8 : localRefute wiresExtra98dec1fdaeda 52613550129 5 1 := verifiedCut (by decide +kernel)
private theorem sub98dec1fdaeda_9 : localRefute wiresExtra98dec1fdaeda 203889 5 1 := verifiedCut (by decide +kernel)
theorem validExtra98dec1fdaeda : ∀ p ∈ pricesExtra98dec1fdaeda, localRefute wiresExtra98dec1fdaeda p.1 (p.2-1) 1 := ball_cons sub98dec1fdaeda_0 (ball_cons sub98dec1fdaeda_1 (ball_cons sub98dec1fdaeda_2 (ball_cons sub98dec1fdaeda_3 (ball_cons sub98dec1fdaeda_4 (ball_cons sub98dec1fdaeda_5 (ball_cons sub98dec1fdaeda_6 (ball_cons sub98dec1fdaeda_7 (ball_cons sub98dec1fdaeda_8 (ball_cons sub98dec1fdaeda_9 (ball_nil))))))))))
def wordsExtra98dec1fdaeda := inputWords wiresExtra98dec1fdaeda 56908537205 1073824869 pricesExtra98dec1fdaeda
def rootsExtra98dec1fdaeda := initialStates wordsExtra98dec1fdaeda 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9
theorem settingsExtra98dec1fdaeda : checkInputs wiresExtra98dec1fdaeda 56908537205 1073824869 55834712336 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9 pricesExtra98dec1fdaeda wordsExtra98dec1fdaeda = true := by decide +kernel
def child98dec1fdaedaB := rootsExtra98dec1fdaeda.flatMap (kidsLB 56908537205 0xffffffffffffffff 0x820820820820820 8)
def child98dec1fdaedaU := rootsExtra98dec1fdaeda.flatMap (kidsLU 56908537205 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
