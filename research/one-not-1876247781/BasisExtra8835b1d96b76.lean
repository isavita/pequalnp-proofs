import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra8835b1d96b76 : List ℕ := [1344, 86016, 352321536, 17448371200, 21810464000, 22548578304]
def pricesExtra8835b1d96b76 : List (ℕ × ℕ) := [(352408896, 7), (5368729600, 4), (22900901184, 6), (22900985856, 6), (335545600, 4), (22548665664, 6), (20800, 4), (87360, 5), (352322880, 5), (83906880, 5)]
private theorem sub8835b1d96b76_0 : localRefute wiresExtra8835b1d96b76 352408896 6 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_1 : localRefute wiresExtra8835b1d96b76 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_2 : localRefute wiresExtra8835b1d96b76 22900901184 5 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_3 : localRefute wiresExtra8835b1d96b76 22900985856 5 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_4 : localRefute wiresExtra8835b1d96b76 335545600 3 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_5 : localRefute wiresExtra8835b1d96b76 22548665664 5 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_6 : localRefute wiresExtra8835b1d96b76 20800 3 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_7 : localRefute wiresExtra8835b1d96b76 87360 4 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_8 : localRefute wiresExtra8835b1d96b76 352322880 4 1 := verifiedCut (by decide +kernel)
private theorem sub8835b1d96b76_9 : localRefute wiresExtra8835b1d96b76 83906880 4 1 := verifiedCut (by decide +kernel)
theorem validExtra8835b1d96b76 : ∀ p ∈ pricesExtra8835b1d96b76, localRefute wiresExtra8835b1d96b76 p.1 (p.2-1) 1 := ball_cons sub8835b1d96b76_0 (ball_cons sub8835b1d96b76_1 (ball_cons sub8835b1d96b76_2 (ball_cons sub8835b1d96b76_3 (ball_cons sub8835b1d96b76_4 (ball_cons sub8835b1d96b76_5 (ball_cons sub8835b1d96b76_6 (ball_cons sub8835b1d96b76_7 (ball_cons sub8835b1d96b76_8 (ball_cons sub8835b1d96b76_9 (ball_nil))))))))))
def wordsExtra8835b1d96b76 := inputWords wiresExtra8835b1d96b76 22900987200 1157710912 pricesExtra8835b1d96b76
def rootsExtra8835b1d96b76 := initialStates wordsExtra8835b1d96b76 0x7ffffffff 0x820820820820820 0x8e38e48a48a2921 8
theorem settingsExtra8835b1d96b76 : checkInputs wiresExtra8835b1d96b76 22900987200 1157710912 21743276288 0x7ffffffff 0x820820820820820 0x8e38e48a48a2921 8 pricesExtra8835b1d96b76 wordsExtra8835b1d96b76 = true := by decide +kernel
def child8835b1d96b76B := rootsExtra8835b1d96b76.flatMap (kidsLB 22900987200 0x7ffffffff 0x820820820820820 7)
def child8835b1d96b76U := rootsExtra8835b1d96b76.flatMap (kidsLU 22900987200 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
