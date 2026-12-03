import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra9285f2994857 : List ℕ := [217088, 889192448, 1090523136, 17448370176, 52345110528]
def pricesExtra9285f2994857 : List (ℕ × ℕ) := [(56707203072, 7), (39728599040, 5), (5452615680, 5), (40349356032, 6), (56908533760, 6), (5368729600, 4), (53435633664, 6), (805502976, 4), (889409536, 6), (22900985856, 6)]
private theorem sub9285f2994857_0 : localRefute wiresExtra9285f2994857 56707203072 6 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_1 : localRefute wiresExtra9285f2994857 39728599040 4 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_2 : localRefute wiresExtra9285f2994857 5452615680 4 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_3 : localRefute wiresExtra9285f2994857 40349356032 5 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_4 : localRefute wiresExtra9285f2994857 56908533760 5 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_5 : localRefute wiresExtra9285f2994857 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_6 : localRefute wiresExtra9285f2994857 53435633664 5 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_7 : localRefute wiresExtra9285f2994857 805502976 3 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_8 : localRefute wiresExtra9285f2994857 889409536 5 1 := verifiedCut (by decide +kernel)
private theorem sub9285f2994857_9 : localRefute wiresExtra9285f2994857 22900985856 5 1 := verifiedCut (by decide +kernel)
theorem validExtra9285f2994857 : ∀ p ∈ pricesExtra9285f2994857, localRefute wiresExtra9285f2994857 p.1 (p.2-1) 1 := ball_cons sub9285f2994857_0 (ball_cons sub9285f2994857_1 (ball_cons sub9285f2994857_2 (ball_cons sub9285f2994857_3 (ball_cons sub9285f2994857_4 (ball_cons sub9285f2994857_5 (ball_cons sub9285f2994857_6 (ball_cons sub9285f2994857_7 (ball_cons sub9285f2994857_8 (ball_cons sub9285f2994857_9 (ball_nil))))))))))
def wordsExtra9285f2994857 := inputWords wiresExtra9285f2994857 57797726208 1694580736 pricesExtra9285f2994857
def rootsExtra9285f2994857 := initialStates wordsExtra9285f2994857 0xfffffffff 0x820820820820820 0x8a29229228a38e1 8
theorem settingsExtra9285f2994857 : checkInputs wiresExtra9285f2994857 57797726208 1694580736 56103145472 0xfffffffff 0x820820820820820 0x8a29229228a38e1 8 pricesExtra9285f2994857 wordsExtra9285f2994857 = true := by decide +kernel
def child9285f2994857B := rootsExtra9285f2994857.flatMap (kidsLB 57797726208 0xfffffffff 0x820820820820820 7)
def child9285f2994857U := rootsExtra9285f2994857.flatMap (kidsLU 57797726208 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
