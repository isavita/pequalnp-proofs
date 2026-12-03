import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2f4bb3c0131b : List ℕ := [29, 1856, 118784, 1560285249, 8724185608, 17448371216]
def pricesExtra2f4bb3c0131b : List (ℕ × ℕ) := [(22900987200, 7), (14176800781, 7), (31138633565, 9), (30534649600, 8), (31625170973, 8), (31625172800, 8), (22548665685, 8), (22900987221, 8), (31625054045, 7), (5368729600, 4)]
private theorem sub2f4bb3c0131b_0 : localRefute wiresExtra2f4bb3c0131b 22900987200 6 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_1 : localRefute wiresExtra2f4bb3c0131b 14176800781 6 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_2 : localRefute wiresExtra2f4bb3c0131b 31138633565 8 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_3 : localRefute wiresExtra2f4bb3c0131b 30534649600 7 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_4 : localRefute wiresExtra2f4bb3c0131b 31625170973 7 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_5 : localRefute wiresExtra2f4bb3c0131b 31625172800 7 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_6 : localRefute wiresExtra2f4bb3c0131b 22548665685 7 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_7 : localRefute wiresExtra2f4bb3c0131b 22900987221 7 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_8 : localRefute wiresExtra2f4bb3c0131b 31625054045 6 1 := verifiedCut (by decide +kernel)
private theorem sub2f4bb3c0131b_9 : localRefute wiresExtra2f4bb3c0131b 5368729600 3 1 := verifiedCut (by decide +kernel)
theorem validExtra2f4bb3c0131b : ∀ p ∈ pricesExtra2f4bb3c0131b, localRefute wiresExtra2f4bb3c0131b p.1 (p.2-1) 1 := ball_cons sub2f4bb3c0131b_0 (ball_cons sub2f4bb3c0131b_1 (ball_cons sub2f4bb3c0131b_2 (ball_cons sub2f4bb3c0131b_3 (ball_cons sub2f4bb3c0131b_4 (ball_cons sub2f4bb3c0131b_5 (ball_cons sub2f4bb3c0131b_6 (ball_cons sub2f4bb3c0131b_7 (ball_cons sub2f4bb3c0131b_8 (ball_cons sub2f4bb3c0131b_9 (ball_nil))))))))))
def wordsExtra2f4bb3c0131b := inputWords wiresExtra2f4bb3c0131b 31625172829 1291928645 pricesExtra2f4bb3c0131b
def rootsExtra2f4bb3c0131b := initialStates wordsExtra2f4bb3c0131b 0xfffffffffffffffffffffffff 0x820820820820820 0x9a38a28a28a18e3 10
theorem settingsExtra2f4bb3c0131b : checkInputs wiresExtra2f4bb3c0131b 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x9a38a28a28a18e3 10 pricesExtra2f4bb3c0131b wordsExtra2f4bb3c0131b = true := by decide +kernel
def child2f4bb3c0131bB := rootsExtra2f4bb3c0131b.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child2f4bb3c0131bU := rootsExtra2f4bb3c0131b.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
