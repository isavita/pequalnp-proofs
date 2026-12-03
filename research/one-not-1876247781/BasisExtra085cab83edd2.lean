import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra085cab83edd2 : List ℕ := [55, 1090523137, 5217730564, 17448370192, 34896740384, 59055800320]
def pricesExtra085cab83edd2 : List (ℕ × ℕ) := [(25082032151, 9), (906190902, 7), (318844947, 7), (22900985856, 7), (55616679987, 9), (20719939584, 7), (59056025655, 9), (58888249398, 8), (54526156850, 8), (25082032128, 7)]
private theorem sub085cab83edd2_0 : localRefute wiresExtra085cab83edd2 25082032151 8 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_1 : localRefute wiresExtra085cab83edd2 906190902 6 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_2 : localRefute wiresExtra085cab83edd2 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_3 : localRefute wiresExtra085cab83edd2 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_4 : localRefute wiresExtra085cab83edd2 55616679987 8 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_5 : localRefute wiresExtra085cab83edd2 20719939584 6 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_6 : localRefute wiresExtra085cab83edd2 59056025655 8 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_7 : localRefute wiresExtra085cab83edd2 58888249398 7 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_8 : localRefute wiresExtra085cab83edd2 54526156850 7 1 := verifiedCut (by decide +kernel)
private theorem sub085cab83edd2_9 : localRefute wiresExtra085cab83edd2 25082032128 6 1 := verifiedCut (by decide +kernel)
theorem validExtra085cab83edd2 : ∀ p ∈ pricesExtra085cab83edd2, localRefute wiresExtra085cab83edd2 p.1 (p.2-1) 1 := ball_cons sub085cab83edd2_0 (ball_cons sub085cab83edd2_1 (ball_cons sub085cab83edd2_2 (ball_cons sub085cab83edd2_3 (ball_cons sub085cab83edd2_4 (ball_cons sub085cab83edd2_5 (ball_cons sub085cab83edd2_6 (ball_cons sub085cab83edd2_7 (ball_cons sub085cab83edd2_8 (ball_cons sub085cab83edd2_9 (ball_nil))))))))))
def wordsExtra085cab83edd2 := inputWords wiresExtra085cab83edd2 59978772535 1728135205 pricesExtra085cab83edd2
def rootsExtra085cab83edd2 := initialStates wordsExtra085cab83edd2 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a18e18e38e1 10
theorem settingsExtra085cab83edd2 : checkInputs wiresExtra085cab83edd2 59978772535 1728135205 58250637330 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a18e18e38e1 10 pricesExtra085cab83edd2 wordsExtra085cab83edd2 = true := by decide +kernel
def child085cab83edd2B := rootsExtra085cab83edd2.flatMap (kidsLB 59978772535 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child085cab83edd2U := rootsExtra085cab83edd2.flatMap (kidsLU 59978772535 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
