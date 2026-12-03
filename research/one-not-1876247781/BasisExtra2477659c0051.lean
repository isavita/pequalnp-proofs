import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2477659c0051 : List ℕ := [3264, 212160, 855638016, 1090523201, 2181046402, 17448371216, 54760833024]
def pricesExtra2477659c0051 : List (ℕ × ℕ) := [(208050, 7), (52613553265, 8), (855850227, 9), (37581109475, 8), (54526160050, 9), (54761045235, 9), (212211, 8), (839068850, 8), (53687299250, 8), (55616679987, 8)]
private theorem sub2477659c0051_0 : localRefute wiresExtra2477659c0051 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_1 : localRefute wiresExtra2477659c0051 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_2 : localRefute wiresExtra2477659c0051 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_3 : localRefute wiresExtra2477659c0051 37581109475 7 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_4 : localRefute wiresExtra2477659c0051 54526160050 8 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_5 : localRefute wiresExtra2477659c0051 54761045235 8 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_6 : localRefute wiresExtra2477659c0051 212211 7 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_7 : localRefute wiresExtra2477659c0051 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_8 : localRefute wiresExtra2477659c0051 53687299250 7 1 := verifiedCut (by decide +kernel)
private theorem sub2477659c0051_9 : localRefute wiresExtra2477659c0051 55616679987 7 1 := verifiedCut (by decide +kernel)
theorem validExtra2477659c0051 : ∀ p ∈ pricesExtra2477659c0051, localRefute wiresExtra2477659c0051 p.1 (p.2-1) 1 := ball_cons sub2477659c0051_0 (ball_cons sub2477659c0051_1 (ball_cons sub2477659c0051_2 (ball_cons sub2477659c0051_3 (ball_cons sub2477659c0051_4 (ball_cons sub2477659c0051_5 (ball_cons sub2477659c0051_6 (ball_cons sub2477659c0051_7 (ball_cons sub2477659c0051_8 (ball_cons sub2477659c0051_9 (ball_nil))))))))))
def wordsExtra2477659c0051 := inputWords wiresExtra2477659c0051 55616683251 1661011169 pricesExtra2477659c0051
def rootsExtra2477659c0051 := initialStates wordsExtra2477659c0051 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a18a3 10
theorem settingsExtra2477659c0051 : checkInputs wiresExtra2477659c0051 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a18a3 10 pricesExtra2477659c0051 wordsExtra2477659c0051 = true := by decide +kernel
def child2477659c0051B := rootsExtra2477659c0051.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child2477659c0051U := rootsExtra2477659c0051.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
