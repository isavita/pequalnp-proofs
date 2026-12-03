import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra290b44617a42 : List ℕ := [1856, 118784, 1098125376, 4363141376, 8726282752, 17452565504, 31138512896]
def pricesExtra290b44617a42 : List (ℕ × ℕ) := [(426086400, 7), (426088000, 8), (27269632000, 8), (494260224, 8), (469878528, 7), (31632656192, 8), (22906492224, 8), (14180209472, 8), (477103872, 7), (27263080000, 8)]
private theorem sub290b44617a42_0 : localRefute wiresExtra290b44617a42 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_1 : localRefute wiresExtra290b44617a42 426088000 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_2 : localRefute wiresExtra290b44617a42 27269632000 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_3 : localRefute wiresExtra290b44617a42 494260224 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_4 : localRefute wiresExtra290b44617a42 469878528 6 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_5 : localRefute wiresExtra290b44617a42 31632656192 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_6 : localRefute wiresExtra290b44617a42 22906492224 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_7 : localRefute wiresExtra290b44617a42 14180209472 7 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_8 : localRefute wiresExtra290b44617a42 477103872 6 1 := verifiedCut (by decide +kernel)
private theorem sub290b44617a42_9 : localRefute wiresExtra290b44617a42 27263080000 7 1 := verifiedCut (by decide +kernel)
theorem validExtra290b44617a42 : ∀ p ∈ pricesExtra290b44617a42, localRefute wiresExtra290b44617a42 p.1 (p.2-1) 1 := ball_cons sub290b44617a42_0 (ball_cons sub290b44617a42_1 (ball_cons sub290b44617a42_2 (ball_cons sub290b44617a42_3 (ball_cons sub290b44617a42_4 (ball_cons sub290b44617a42_5 (ball_cons sub290b44617a42_6 (ball_cons sub290b44617a42_7 (ball_cons sub290b44617a42_8 (ball_cons sub290b44617a42_9 (ball_nil))))))))))
def wordsExtra290b44617a42 := inputWords wiresExtra290b44617a42 31632774976 1297433664 pricesExtra290b44617a42
def rootsExtra290b44617a42 := initialStates wordsExtra290b44617a42 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28a38a28a3 10
theorem settingsExtra290b44617a42 : checkInputs wiresExtra290b44617a42 31632774976 1297433664 30335341312 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a38a28a38a28a3 10 pricesExtra290b44617a42 wordsExtra290b44617a42 = true := by decide +kernel
def child290b44617a42B := rootsExtra290b44617a42.flatMap (kidsLB 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child290b44617a42U := rootsExtra290b44617a42.flatMap (kidsLU 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
