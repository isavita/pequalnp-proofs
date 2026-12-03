import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra35c32d8e50b4 : List ℕ := [3776, 241664, 1074008128, 2148016256, 17184130048, 34368260096, 63350767616]
def pricesExtra35c32d8e50b4 : List (ℕ × ℕ) := [(61218459648, 8), (46182349504, 8), (62292471424, 8), (15711936, 8), (63366237888, 8), (28998219456, 8), (61218463296, 8), (26850201600, 6), (11451072, 7), (62292233856, 7)]
private theorem sub35c32d8e50b4_0 : localRefute wiresExtra35c32d8e50b4 61218459648 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_1 : localRefute wiresExtra35c32d8e50b4 46182349504 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_2 : localRefute wiresExtra35c32d8e50b4 62292471424 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_3 : localRefute wiresExtra35c32d8e50b4 15711936 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_4 : localRefute wiresExtra35c32d8e50b4 63366237888 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_5 : localRefute wiresExtra35c32d8e50b4 28998219456 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_6 : localRefute wiresExtra35c32d8e50b4 61218463296 7 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_7 : localRefute wiresExtra35c32d8e50b4 26850201600 5 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_8 : localRefute wiresExtra35c32d8e50b4 11451072 6 1 := verifiedCut (by decide +kernel)
private theorem sub35c32d8e50b4_9 : localRefute wiresExtra35c32d8e50b4 62292233856 6 1 := verifiedCut (by decide +kernel)
theorem validExtra35c32d8e50b4 : ∀ p ∈ pricesExtra35c32d8e50b4, localRefute wiresExtra35c32d8e50b4 p.1 (p.2-1) 1 := ball_cons sub35c32d8e50b4_0 (ball_cons sub35c32d8e50b4_1 (ball_cons sub35c32d8e50b4_2 (ball_cons sub35c32d8e50b4_3 (ball_cons sub35c32d8e50b4_4 (ball_cons sub35c32d8e50b4_5 (ball_cons sub35c32d8e50b4_6 (ball_cons sub35c32d8e50b4_7 (ball_cons sub35c32d8e50b4_8 (ball_cons sub35c32d8e50b4_9 (ball_nil))))))))))
def wordsExtra35c32d8e50b4 := inputWords wiresExtra35c32d8e50b4 63366479552 1086653632 pricesExtra35c32d8e50b4
def rootsExtra35c32d8e50b4 := initialStates wordsExtra35c32d8e50b4 0xffffffffffffffffffffffff 0x820820820820820 0x8e39228a28a28a2 10
theorem settingsExtra35c32d8e50b4 : checkInputs wiresExtra35c32d8e50b4 63366479552 1086653632 62279825920 0xffffffffffffffffffffffff 0x820820820820820 0x8e39228a28a28a2 10 pricesExtra35c32d8e50b4 wordsExtra35c32d8e50b4 = true := by decide +kernel
def child35c32d8e50b4B := rootsExtra35c32d8e50b4.flatMap (kidsLB 63366479552 0xffffffffffffffffffffffff 0x820820820820820 9)
def child35c32d8e50b4U := rootsExtra35c32d8e50b4.flatMap (kidsLU 63366479552 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
