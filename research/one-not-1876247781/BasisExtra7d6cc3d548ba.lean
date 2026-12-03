import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7d6cc3d548ba : List ℕ := [1856, 118784, 1090523229, 4362092804, 8724185608, 17448371216, 31138512896]
def pricesExtra7d6cc3d548ba : List (ℕ × ℕ) := [(419534425, 8), (486659933, 9), (27263080025, 9), (31625170973, 8), (31625054045, 8), (469878528, 7), (22900987221, 8), (14176801613, 8), (486541149, 7), (486658077, 7)]
private theorem sub7d6cc3d548ba_0 : localRefute wiresExtra7d6cc3d548ba 419534425 7 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_1 : localRefute wiresExtra7d6cc3d548ba 486659933 8 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_2 : localRefute wiresExtra7d6cc3d548ba 27263080025 8 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_3 : localRefute wiresExtra7d6cc3d548ba 31625170973 7 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_4 : localRefute wiresExtra7d6cc3d548ba 31625054045 7 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_5 : localRefute wiresExtra7d6cc3d548ba 469878528 6 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_6 : localRefute wiresExtra7d6cc3d548ba 22900987221 7 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_7 : localRefute wiresExtra7d6cc3d548ba 14176801613 7 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_8 : localRefute wiresExtra7d6cc3d548ba 486541149 6 1 := verifiedCut (by decide +kernel)
private theorem sub7d6cc3d548ba_9 : localRefute wiresExtra7d6cc3d548ba 486658077 6 1 := verifiedCut (by decide +kernel)
theorem validExtra7d6cc3d548ba : ∀ p ∈ pricesExtra7d6cc3d548ba, localRefute wiresExtra7d6cc3d548ba p.1 (p.2-1) 1 := ball_cons sub7d6cc3d548ba_0 (ball_cons sub7d6cc3d548ba_1 (ball_cons sub7d6cc3d548ba_2 (ball_cons sub7d6cc3d548ba_3 (ball_cons sub7d6cc3d548ba_4 (ball_cons sub7d6cc3d548ba_5 (ball_cons sub7d6cc3d548ba_6 (ball_cons sub7d6cc3d548ba_7 (ball_cons sub7d6cc3d548ba_8 (ball_cons sub7d6cc3d548ba_9 (ball_nil))))))))))
def wordsExtra7d6cc3d548ba := inputWords wiresExtra7d6cc3d548ba 31625172829 1291928645 pricesExtra7d6cc3d548ba
def rootsExtra7d6cc3d548ba := initialStates wordsExtra7d6cc3d548ba 0xfffffffffffffffffffffffff 0x820820820820820 0x8e38a28e28a1862 10
theorem settingsExtra7d6cc3d548ba : checkInputs wiresExtra7d6cc3d548ba 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8e38a28e28a1862 10 pricesExtra7d6cc3d548ba wordsExtra7d6cc3d548ba = true := by decide +kernel
def child7d6cc3d548baB := rootsExtra7d6cc3d548ba.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child7d6cc3d548baU := rootsExtra7d6cc3d548ba.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
