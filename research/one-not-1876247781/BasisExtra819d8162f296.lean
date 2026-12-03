import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra819d8162f296 : List ℕ := [1344, 86016, 352321536, 4362092800, 17448371200, 22817080320]
def pricesExtra819d8162f296 : List (ℕ × ℕ) := [(22548665664, 7), (83906880, 5), (22900985856, 6), (22900901184, 6), (5368729600, 4), (22548664320, 5), (20800, 4), (5452615680, 5), (285283392, 5), (18253681728, 4)]
private theorem sub819d8162f296_0 : localRefute wiresExtra819d8162f296 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_1 : localRefute wiresExtra819d8162f296 83906880 4 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_2 : localRefute wiresExtra819d8162f296 22900985856 5 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_3 : localRefute wiresExtra819d8162f296 22900901184 5 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_4 : localRefute wiresExtra819d8162f296 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_5 : localRefute wiresExtra819d8162f296 22548664320 4 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_6 : localRefute wiresExtra819d8162f296 20800 3 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_7 : localRefute wiresExtra819d8162f296 5452615680 4 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_8 : localRefute wiresExtra819d8162f296 285283392 4 1 := verifiedCut (by decide +kernel)
private theorem sub819d8162f296_9 : localRefute wiresExtra819d8162f296 18253681728 3 1 := verifiedCut (by decide +kernel)
theorem validExtra819d8162f296 : ∀ p ∈ pricesExtra819d8162f296, localRefute wiresExtra819d8162f296 p.1 (p.2-1) 1 := ball_cons sub819d8162f296_0 (ball_cons sub819d8162f296_1 (ball_cons sub819d8162f296_2 (ball_cons sub819d8162f296_3 (ball_cons sub819d8162f296_4 (ball_cons sub819d8162f296_5 (ball_cons sub819d8162f296_6 (ball_cons sub819d8162f296_7 (ball_cons sub819d8162f296_8 (ball_cons sub819d8162f296_9 (ball_nil))))))))))
def wordsExtra819d8162f296 := inputWords wiresExtra819d8162f296 22900987200 1157710912 pricesExtra819d8162f296
def rootsExtra819d8162f296 := initialStates wordsExtra819d8162f296 0x7ffffffff 0x820820820820820 0x9238e48e48a28e1 8
theorem settingsExtra819d8162f296 : checkInputs wiresExtra819d8162f296 22900987200 1157710912 21743276288 0x7ffffffff 0x820820820820820 0x9238e48e48a28e1 8 pricesExtra819d8162f296 wordsExtra819d8162f296 = true := by decide +kernel
def child819d8162f296B := rootsExtra819d8162f296.flatMap (kidsLB 22900987200 0x7ffffffff 0x820820820820820 7)
def child819d8162f296U := rootsExtra819d8162f296.flatMap (kidsLU 22900987200 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
