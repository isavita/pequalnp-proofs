import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra43ee3d69deab : List ℕ := [3520, 225280, 2147491970, 4294983991, 17179935760, 34359871520, 59055800320]
def pricesExtra43ee3d69deab : List (ℕ × ℕ) := [(22548664341, 7), (7516221895, 8), (24696156183, 8), (22548665685, 8), (56908533813, 8), (59055803895, 8), (24696157632, 8), (56908537152, 8), (56908537205, 8), (24696157655, 8)]
private theorem sub43ee3d69deab_0 : localRefute wiresExtra43ee3d69deab 22548664341 6 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_1 : localRefute wiresExtra43ee3d69deab 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_2 : localRefute wiresExtra43ee3d69deab 24696156183 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_3 : localRefute wiresExtra43ee3d69deab 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_4 : localRefute wiresExtra43ee3d69deab 56908533813 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_5 : localRefute wiresExtra43ee3d69deab 59055803895 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_6 : localRefute wiresExtra43ee3d69deab 24696157632 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_7 : localRefute wiresExtra43ee3d69deab 56908537152 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_8 : localRefute wiresExtra43ee3d69deab 56908537205 7 1 := verifiedCut (by decide +kernel)
private theorem sub43ee3d69deab_9 : localRefute wiresExtra43ee3d69deab 24696157655 7 1 := verifiedCut (by decide +kernel)
theorem validExtra43ee3d69deab : ∀ p ∈ pricesExtra43ee3d69deab, localRefute wiresExtra43ee3d69deab p.1 (p.2-1) 1 := ball_cons sub43ee3d69deab_0 (ball_cons sub43ee3d69deab_1 (ball_cons sub43ee3d69deab_2 (ball_cons sub43ee3d69deab_3 (ball_cons sub43ee3d69deab_4 (ball_cons sub43ee3d69deab_5 (ball_cons sub43ee3d69deab_6 (ball_cons sub43ee3d69deab_7 (ball_cons sub43ee3d69deab_8 (ball_cons sub43ee3d69deab_9 (ball_nil))))))))))
def wordsExtra43ee3d69deab := inputWords wiresExtra43ee3d69deab 59056029175 1073824997 pricesExtra43ee3d69deab
def rootsExtra43ee3d69deab := initialStates wordsExtra43ee3d69deab 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10
theorem settingsExtra43ee3d69deab : checkInputs wiresExtra43ee3d69deab 59056029175 1073824997 57982204178 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a28a28a28a3 10 pricesExtra43ee3d69deab wordsExtra43ee3d69deab = true := by decide +kernel
def child43ee3d69deabB := rootsExtra43ee3d69deab.flatMap (kidsLB 59056029175 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child43ee3d69deabU := rootsExtra43ee3d69deab.flatMap (kidsLU 59056029175 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
