import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra085ecd828a12 : List ℕ := [3520, 225280, 2147491970, 4294983940, 17179935760, 18253681745, 59055800320]
def pricesExtra085ecd828a12 : List (ℕ × ℕ) := [(52613349425, 7), (52613550129, 8), (220533, 8), (54761045235, 9), (208050, 8), (41876093415, 9), (56908537205, 9), (54760836339, 8), (52613553265, 8), (203889, 7)]
private theorem sub085ecd828a12_0 : localRefute wiresExtra085ecd828a12 52613349425 6 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_1 : localRefute wiresExtra085ecd828a12 52613550129 7 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_2 : localRefute wiresExtra085ecd828a12 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_3 : localRefute wiresExtra085ecd828a12 54761045235 8 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_4 : localRefute wiresExtra085ecd828a12 208050 7 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_5 : localRefute wiresExtra085ecd828a12 41876093415 8 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_6 : localRefute wiresExtra085ecd828a12 56908537205 8 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_7 : localRefute wiresExtra085ecd828a12 54760836339 7 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_8 : localRefute wiresExtra085ecd828a12 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sub085ecd828a12_9 : localRefute wiresExtra085ecd828a12 203889 6 1 := verifiedCut (by decide +kernel)
theorem validExtra085ecd828a12 : ∀ p ∈ pricesExtra085ecd828a12, localRefute wiresExtra085ecd828a12 p.1 (p.2-1) 1 := ball_cons sub085ecd828a12_0 (ball_cons sub085ecd828a12_1 (ball_cons sub085ecd828a12_2 (ball_cons sub085ecd828a12_3 (ball_cons sub085ecd828a12_4 (ball_cons sub085ecd828a12_5 (ball_cons sub085ecd828a12_6 (ball_cons sub085ecd828a12_7 (ball_cons sub085ecd828a12_8 (ball_cons sub085ecd828a12_9 (ball_nil))))))))))
def wordsExtra085ecd828a12 := inputWords wiresExtra085ecd828a12 59056029175 1073824997 pricesExtra085ecd828a12
def rootsExtra085ecd828a12 := initialStates wordsExtra085ecd828a12 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a18628628a3 10
theorem settingsExtra085ecd828a12 : checkInputs wiresExtra085ecd828a12 59056029175 1073824997 57982204178 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a18628628a3 10 pricesExtra085ecd828a12 wordsExtra085ecd828a12 = true := by decide +kernel
def child085ecd828a12B := rootsExtra085ecd828a12.flatMap (kidsLB 59056029175 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child085ecd828a12U := rootsExtra085ecd828a12.flatMap (kidsLU 59056029175 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
