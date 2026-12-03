import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra29edbf95ca96 : List ℕ := [249856, 1090785280, 5319442432, 17452564480, 34905128960, 65498251264]
def pricesExtra29edbf95ca96 : List (ℕ × ℕ) := [(494260224, 7), (65447116800, 8), (62174760960, 9), (48330362880, 8), (1022607360, 7), (31632773120, 8), (1039650816, 8), (61218459648, 8), (49085337600, 8), (66537652224, 7)]
private theorem sub29edbf95ca96_0 : localRefute wiresExtra29edbf95ca96 494260224 6 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_1 : localRefute wiresExtra29edbf95ca96 65447116800 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_2 : localRefute wiresExtra29edbf95ca96 62174760960 8 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_3 : localRefute wiresExtra29edbf95ca96 48330362880 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_4 : localRefute wiresExtra29edbf95ca96 1022607360 6 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_5 : localRefute wiresExtra29edbf95ca96 31632773120 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_6 : localRefute wiresExtra29edbf95ca96 1039650816 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_7 : localRefute wiresExtra29edbf95ca96 61218459648 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_8 : localRefute wiresExtra29edbf95ca96 49085337600 7 1 := verifiedCut (by decide +kernel)
private theorem sub29edbf95ca96_9 : localRefute wiresExtra29edbf95ca96 66537652224 6 1 := verifiedCut (by decide +kernel)
theorem validExtra29edbf95ca96 : ∀ p ∈ pricesExtra29edbf95ca96, localRefute wiresExtra29edbf95ca96 p.1 (p.2-1) 1 := ball_cons sub29edbf95ca96_0 (ball_cons sub29edbf95ca96_1 (ball_cons sub29edbf95ca96_2 (ball_cons sub29edbf95ca96_3 (ball_cons sub29edbf95ca96_4 (ball_cons sub29edbf95ca96_5 (ball_cons sub29edbf95ca96_6 (ball_cons sub29edbf95ca96_7 (ball_cons sub29edbf95ca96_8 (ball_cons sub29edbf95ca96_9 (ball_nil))))))))))
def wordsExtra29edbf95ca96 := inputWords wiresExtra29edbf95ca96 66537902080 1842692096 pricesExtra29edbf95ca96
def rootsExtra29edbf95ca96 := initialStates wordsExtra29edbf95ca96 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28a38a18a3 10
theorem settingsExtra29edbf95ca96 : checkInputs wiresExtra29edbf95ca96 66537902080 1842692096 64695209984 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a28a38a18a3 10 pricesExtra29edbf95ca96 wordsExtra29edbf95ca96 = true := by decide +kernel
def child29edbf95ca96B := rootsExtra29edbf95ca96.flatMap (kidsLB 66537902080 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child29edbf95ca96U := rootsExtra29edbf95ca96.flatMap (kidsLU 66537902080 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
