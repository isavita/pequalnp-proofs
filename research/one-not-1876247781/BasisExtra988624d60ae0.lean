import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra988624d60ae0 : List ℕ := [3264, 208896, 855638016, 1090523201, 2181046402, 17448371216, 55029335056]
def pricesExtra988624d60ae0 : List (ℕ × ℕ) := [(37581109475, 8), (52613553265, 8), (208050, 8), (53687299250, 8), (587204835, 6), (55616474355, 8), (55616679987, 8), (36507224226, 5), (855850227, 9), (838864050, 7)]
private theorem sub988624d60ae0_0 : localRefute wiresExtra988624d60ae0 37581109475 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_1 : localRefute wiresExtra988624d60ae0 52613553265 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_2 : localRefute wiresExtra988624d60ae0 208050 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_3 : localRefute wiresExtra988624d60ae0 53687299250 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_4 : localRefute wiresExtra988624d60ae0 587204835 5 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_5 : localRefute wiresExtra988624d60ae0 55616474355 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_6 : localRefute wiresExtra988624d60ae0 55616679987 7 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_7 : localRefute wiresExtra988624d60ae0 36507224226 4 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_8 : localRefute wiresExtra988624d60ae0 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem sub988624d60ae0_9 : localRefute wiresExtra988624d60ae0 838864050 6 1 := verifiedCut (by decide +kernel)
theorem validExtra988624d60ae0 : ∀ p ∈ pricesExtra988624d60ae0, localRefute wiresExtra988624d60ae0 p.1 (p.2-1) 1 := ball_cons sub988624d60ae0_0 (ball_cons sub988624d60ae0_1 (ball_cons sub988624d60ae0_2 (ball_cons sub988624d60ae0_3 (ball_cons sub988624d60ae0_4 (ball_cons sub988624d60ae0_5 (ball_cons sub988624d60ae0_6 (ball_cons sub988624d60ae0_7 (ball_cons sub988624d60ae0_8 (ball_cons sub988624d60ae0_9 (ball_nil))))))))))
def wordsExtra988624d60ae0 := inputWords wiresExtra988624d60ae0 55616683251 1661011169 pricesExtra988624d60ae0
def rootsExtra988624d60ae0 := initialStates wordsExtra988624d60ae0 0xfffffffffffffffffffffffff 0x820820820820820 0x8e19628a48a28a2 10
theorem settingsExtra988624d60ae0 : checkInputs wiresExtra988624d60ae0 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8e19628a48a28a2 10 pricesExtra988624d60ae0 wordsExtra988624d60ae0 = true := by decide +kernel
def child988624d60ae0B := rootsExtra988624d60ae0.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child988624d60ae0U := rootsExtra988624d60ae0.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
