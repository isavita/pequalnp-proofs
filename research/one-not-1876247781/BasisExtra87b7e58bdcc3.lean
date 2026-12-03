import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra87b7e58bdcc3 : List ℕ := [31, 1984, 126976, 1074008129, 2148016258, 4296032516, 17184130064, 33285996544]
def pricesExtra87b7e58bdcc3 : List (ℕ × ℕ) := [(3994560, 8), (7866270, 8), (8255455, 9), (33294125023, 9), (33294251968, 9), (6656025, 6), (13962104832, 6), (32220120960, 7), (31146233885, 8), (26850201600, 6)]
private theorem sub87b7e58bdcc3_0 : localRefute wiresExtra87b7e58bdcc3 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_1 : localRefute wiresExtra87b7e58bdcc3 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_2 : localRefute wiresExtra87b7e58bdcc3 8255455 8 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_3 : localRefute wiresExtra87b7e58bdcc3 33294125023 8 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_4 : localRefute wiresExtra87b7e58bdcc3 33294251968 8 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_5 : localRefute wiresExtra87b7e58bdcc3 6656025 5 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_6 : localRefute wiresExtra87b7e58bdcc3 13962104832 5 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_7 : localRefute wiresExtra87b7e58bdcc3 32220120960 6 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_8 : localRefute wiresExtra87b7e58bdcc3 31146233885 7 1 := verifiedCut (by decide +kernel)
private theorem sub87b7e58bdcc3_9 : localRefute wiresExtra87b7e58bdcc3 26850201600 5 1 := verifiedCut (by decide +kernel)
theorem validExtra87b7e58bdcc3 : ∀ p ∈ pricesExtra87b7e58bdcc3, localRefute wiresExtra87b7e58bdcc3 p.1 (p.2-1) 1 := ball_cons sub87b7e58bdcc3_0 (ball_cons sub87b7e58bdcc3_1 (ball_cons sub87b7e58bdcc3_2 (ball_cons sub87b7e58bdcc3_3 (ball_cons sub87b7e58bdcc3_4 (ball_cons sub87b7e58bdcc3_5 (ball_cons sub87b7e58bdcc3_6 (ball_cons sub87b7e58bdcc3_7 (ball_cons sub87b7e58bdcc3_8 (ball_cons sub87b7e58bdcc3_9 (ball_nil))))))))))
def wordsExtra87b7e58bdcc3 := inputWords wiresExtra87b7e58bdcc3 33294251999 1079329989 pricesExtra87b7e58bdcc3
def rootsExtra87b7e58bdcc3 := initialStates wordsExtra87b7e58bdcc3 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9639259628a28e3 11
theorem settingsExtra87b7e58bdcc3 : checkInputs wiresExtra87b7e58bdcc3 33294251999 1079329989 32214922010 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9639259628a28e3 11 pricesExtra87b7e58bdcc3 wordsExtra87b7e58bdcc3 = true := by decide +kernel
def child87b7e58bdcc3B := rootsExtra87b7e58bdcc3.flatMap (kidsLB 33294251999 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def child87b7e58bdcc3U := rootsExtra87b7e58bdcc3.flatMap (kidsLU 33294251999 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
end PEqualNP.Outside.V_meta_124687__k15
