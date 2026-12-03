import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra3888eea73c0d : List ℕ := [51, 3264, 855638016, 1090523201, 17448371216, 55297837088]
def pricesExtra3888eea73c0d : List (ℕ × ℕ) := [(54526156850, 8), (55616679987, 9), (318844947, 7), (55616683200, 8), (54761045235, 8), (52613550129, 7), (855850227, 9), (20719939584, 7), (53435633664, 7), (20719940819, 9)]
private theorem sub3888eea73c0d_0 : localRefute wiresExtra3888eea73c0d 54526156850 7 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_1 : localRefute wiresExtra3888eea73c0d 55616679987 8 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_2 : localRefute wiresExtra3888eea73c0d 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_3 : localRefute wiresExtra3888eea73c0d 55616683200 7 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_4 : localRefute wiresExtra3888eea73c0d 54761045235 7 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_5 : localRefute wiresExtra3888eea73c0d 52613550129 6 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_6 : localRefute wiresExtra3888eea73c0d 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_7 : localRefute wiresExtra3888eea73c0d 20719939584 6 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_8 : localRefute wiresExtra3888eea73c0d 53435633664 6 1 := verifiedCut (by decide +kernel)
private theorem sub3888eea73c0d_9 : localRefute wiresExtra3888eea73c0d 20719940819 8 1 := verifiedCut (by decide +kernel)
theorem validExtra3888eea73c0d : ∀ p ∈ pricesExtra3888eea73c0d, localRefute wiresExtra3888eea73c0d p.1 (p.2-1) 1 := ball_cons sub3888eea73c0d_0 (ball_cons sub3888eea73c0d_1 (ball_cons sub3888eea73c0d_2 (ball_cons sub3888eea73c0d_3 (ball_cons sub3888eea73c0d_4 (ball_cons sub3888eea73c0d_5 (ball_cons sub3888eea73c0d_6 (ball_cons sub3888eea73c0d_7 (ball_cons sub3888eea73c0d_8 (ball_cons sub3888eea73c0d_9 (ball_nil))))))))))
def wordsExtra3888eea73c0d := inputWords wiresExtra3888eea73c0d 55616683251 1661011169 pricesExtra3888eea73c0d
def rootsExtra3888eea73c0d := initialStates wordsExtra3888eea73c0d 0xfffffffffffffffffffffffff 0x820820820820820 0x8638e18e28a3862 10
theorem settingsExtra3888eea73c0d : checkInputs wiresExtra3888eea73c0d 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8638e18e28a3862 10 pricesExtra3888eea73c0d wordsExtra3888eea73c0d = true := by decide +kernel
def child3888eea73c0dB := rootsExtra3888eea73c0d.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child3888eea73c0dU := rootsExtra3888eea73c0d.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
