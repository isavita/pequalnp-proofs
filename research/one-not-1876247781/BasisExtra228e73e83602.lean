import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra228e73e83602 : List ℕ := [1984, 126976, 17043520, 34087040, 75251968, 136348160, 272696320]
def pricesExtra228e73e83602 : List (ℕ × ℕ) := [(477103872, 7), (511182720, 8), (477218560, 8), (494143296, 8), (391999488, 7), (419534400, 7), (255652800, 8), (494260224, 7), (357913920, 7), (436315776, 7)]
private theorem sub228e73e83602_0 : localRefute wiresExtra228e73e83602 477103872 6 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_1 : localRefute wiresExtra228e73e83602 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_2 : localRefute wiresExtra228e73e83602 477218560 7 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_3 : localRefute wiresExtra228e73e83602 494143296 7 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_4 : localRefute wiresExtra228e73e83602 391999488 6 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_5 : localRefute wiresExtra228e73e83602 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_6 : localRefute wiresExtra228e73e83602 255652800 7 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_7 : localRefute wiresExtra228e73e83602 494260224 6 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_8 : localRefute wiresExtra228e73e83602 357913920 6 1 := verifiedCut (by decide +kernel)
private theorem sub228e73e83602_9 : localRefute wiresExtra228e73e83602 436315776 6 1 := verifiedCut (by decide +kernel)
theorem validExtra228e73e83602 : ∀ p ∈ pricesExtra228e73e83602, localRefute wiresExtra228e73e83602 p.1 (p.2-1) 1 := ball_cons sub228e73e83602_0 (ball_cons sub228e73e83602_1 (ball_cons sub228e73e83602_2 (ball_cons sub228e73e83602_3 (ball_cons sub228e73e83602_4 (ball_cons sub228e73e83602_5 (ball_cons sub228e73e83602_6 (ball_cons sub228e73e83602_7 (ball_cons sub228e73e83602_8 (ball_cons sub228e73e83602_9 (ball_nil))))))))))
def wordsExtra228e73e83602 := inputWords wiresExtra228e73e83602 528349120 257246400 pricesExtra228e73e83602
def rootsExtra228e73e83602 := initialStates wordsExtra228e73e83602 0xffffffffffffffffffffffff 0x820820820820820 0x8e38e28e38a28a3 10
theorem settingsExtra228e73e83602 : checkInputs wiresExtra228e73e83602 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 0x8e38e28e38a28a3 10 pricesExtra228e73e83602 wordsExtra228e73e83602 = true := by decide +kernel
def child228e73e83602B := rootsExtra228e73e83602.flatMap (kidsLB 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
def child228e73e83602U := rootsExtra228e73e83602.flatMap (kidsLU 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
