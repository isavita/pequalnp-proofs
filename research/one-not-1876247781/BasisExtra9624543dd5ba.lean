import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra9624543dd5ba : List ℕ := [1856, 118784, 67125504, 268502016, 402753024, 486539264]
def pricesExtra9624543dd5ba : List (ℕ × ℕ) := [(54080, 5), (419432000, 5), (402751488, 4), (83906880, 5), (419534400, 6), (218157888, 6), (20800, 4), (402654720, 4), (120640, 6), (486541120, 6)]
private theorem sub9624543dd5ba_0 : localRefute wiresExtra9624543dd5ba 54080 4 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_1 : localRefute wiresExtra9624543dd5ba 419432000 4 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_2 : localRefute wiresExtra9624543dd5ba 402751488 3 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_3 : localRefute wiresExtra9624543dd5ba 83906880 4 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_4 : localRefute wiresExtra9624543dd5ba 419534400 5 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_5 : localRefute wiresExtra9624543dd5ba 218157888 5 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_6 : localRefute wiresExtra9624543dd5ba 20800 3 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_7 : localRefute wiresExtra9624543dd5ba 402654720 3 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_8 : localRefute wiresExtra9624543dd5ba 120640 5 1 := verifiedCut (by decide +kernel)
private theorem sub9624543dd5ba_9 : localRefute wiresExtra9624543dd5ba 486541120 5 1 := verifiedCut (by decide +kernel)
theorem validExtra9624543dd5ba : ∀ p ∈ pricesExtra9624543dd5ba, localRefute wiresExtra9624543dd5ba p.1 (p.2-1) 1 := ball_cons sub9624543dd5ba_0 (ball_cons sub9624543dd5ba_1 (ball_cons sub9624543dd5ba_2 (ball_cons sub9624543dd5ba_3 (ball_cons sub9624543dd5ba_4 (ball_cons sub9624543dd5ba_5 (ball_cons sub9624543dd5ba_6 (ball_cons sub9624543dd5ba_7 (ball_cons sub9624543dd5ba_8 (ball_cons sub9624543dd5ba_9 (ball_nil))))))))))
def wordsExtra9624543dd5ba := inputWords wiresExtra9624543dd5ba 486659904 218186816 pricesExtra9624543dd5ba
def rootsExtra9624543dd5ba := initialStates wordsExtra9624543dd5ba 0x7ffffffff 0x820820820820820 0x8a29248a28e48e3 8
theorem settingsExtra9624543dd5ba : checkInputs wiresExtra9624543dd5ba 486659904 218186816 268473088 0x7ffffffff 0x820820820820820 0x8a29248a28e48e3 8 pricesExtra9624543dd5ba wordsExtra9624543dd5ba = true := by decide +kernel
def child9624543dd5baB := rootsExtra9624543dd5ba.flatMap (kidsLB 486659904 0x7ffffffff 0x820820820820820 7)
def child9624543dd5baU := rootsExtra9624543dd5ba.flatMap (kidsLU 486659904 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
