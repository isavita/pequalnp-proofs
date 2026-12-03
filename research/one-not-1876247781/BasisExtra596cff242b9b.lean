import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra596cff242b9b : List ℕ := [54, 221184, 33562754, 268502032, 335627540, 905969664]
def pricesExtra596cff242b9b : List (ℕ × ℕ) := [(158118, 7), (838864050, 8), (224694, 8), (637692326, 8), (905973174, 8), (335627520, 5), (906194304, 7), (1300, 4), (872631604, 7), (369190294, 8)]
private theorem sub596cff242b9b_0 : localRefute wiresExtra596cff242b9b 158118 6 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_1 : localRefute wiresExtra596cff242b9b 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_2 : localRefute wiresExtra596cff242b9b 224694 7 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_3 : localRefute wiresExtra596cff242b9b 637692326 7 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_4 : localRefute wiresExtra596cff242b9b 905973174 7 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_5 : localRefute wiresExtra596cff242b9b 335627520 4 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_6 : localRefute wiresExtra596cff242b9b 906194304 6 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_7 : localRefute wiresExtra596cff242b9b 1300 3 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_8 : localRefute wiresExtra596cff242b9b 872631604 6 1 := verifiedCut (by decide +kernel)
private theorem sub596cff242b9b_9 : localRefute wiresExtra596cff242b9b 369190294 7 1 := verifiedCut (by decide +kernel)
theorem validExtra596cff242b9b : ∀ p ∈ pricesExtra596cff242b9b, localRefute wiresExtra596cff242b9b p.1 (p.2-1) 1 := ball_cons sub596cff242b9b_0 (ball_cons sub596cff242b9b_1 (ball_cons sub596cff242b9b_2 (ball_cons sub596cff242b9b_3 (ball_cons sub596cff242b9b_4 (ball_cons sub596cff242b9b_5 (ball_cons sub596cff242b9b_6 (ball_cons sub596cff242b9b_7 (ball_cons sub596cff242b9b_8 (ball_cons sub596cff242b9b_9 (ball_nil))))))))))
def wordsExtra596cff242b9b := inputWords wiresExtra596cff242b9b 906194358 637617316 pricesExtra596cff242b9b
def rootsExtra596cff242b9b := initialStates wordsExtra596cff242b9b 0x7fffffffffffffff 0x820820820820820 0x862962921861862 9
theorem settingsExtra596cff242b9b : checkInputs wiresExtra596cff242b9b 906194358 637617316 268577042 0x7fffffffffffffff 0x820820820820820 0x862962921861862 9 pricesExtra596cff242b9b wordsExtra596cff242b9b = true := by decide +kernel
def child596cff242b9bB := rootsExtra596cff242b9b.flatMap (kidsLB 906194358 0x7fffffffffffffff 0x820820820820820 8)
def child596cff242b9bU := rootsExtra596cff242b9b.flatMap (kidsLU 906194358 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
