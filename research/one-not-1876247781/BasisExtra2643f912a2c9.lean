import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2643f912a2c9 : List ℕ := [1984, 8126464, 520093696, 2181562496, 4363124992, 8726249984, 17452499968, 33285996544]
def pricesExtra2643f912a2c9 : List (ℕ × ℕ) := [(7518028224, 6), (20724842496, 6), (22900901184, 6), (528222144, 8), (25087968704, 8), (29444015808, 7), (31632654336, 7), (16361718720, 8), (33294124992, 8), (29451093696, 8)]
private theorem sub2643f912a2c9_0 : localRefute wiresExtra2643f912a2c9 7518028224 5 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_1 : localRefute wiresExtra2643f912a2c9 20724842496 5 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_2 : localRefute wiresExtra2643f912a2c9 22900901184 5 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_3 : localRefute wiresExtra2643f912a2c9 528222144 7 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_4 : localRefute wiresExtra2643f912a2c9 25087968704 7 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_5 : localRefute wiresExtra2643f912a2c9 29444015808 6 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_6 : localRefute wiresExtra2643f912a2c9 31632654336 6 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_7 : localRefute wiresExtra2643f912a2c9 16361718720 7 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_8 : localRefute wiresExtra2643f912a2c9 33294124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub2643f912a2c9_9 : localRefute wiresExtra2643f912a2c9 29451093696 7 1 := verifiedCut (by decide +kernel)
theorem validExtra2643f912a2c9 : ∀ p ∈ pricesExtra2643f912a2c9, localRefute wiresExtra2643f912a2c9 p.1 (p.2-1) 1 := ball_cons sub2643f912a2c9_0 (ball_cons sub2643f912a2c9_1 (ball_cons sub2643f912a2c9_2 (ball_cons sub2643f912a2c9_3 (ball_cons sub2643f912a2c9_4 (ball_cons sub2643f912a2c9_5 (ball_cons sub2643f912a2c9_6 (ball_cons sub2643f912a2c9_7 (ball_cons sub2643f912a2c9_8 (ball_cons sub2643f912a2c9_9 (ball_nil))))))))))
def wordsExtra2643f912a2c9 := inputWords wiresExtra2643f912a2c9 33814218688 1330906304 pricesExtra2643f912a2c9
def rootsExtra2643f912a2c9 := initialStates wordsExtra2643f912a2c9 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a38e28a4924 10
theorem settingsExtra2643f912a2c9 : checkInputs wiresExtra2643f912a2c9 33814218688 1330906304 32483312384 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a28a38e28a4924 10 pricesExtra2643f912a2c9 wordsExtra2643f912a2c9 = true := by decide +kernel
def child2643f912a2c9B := rootsExtra2643f912a2c9.flatMap (kidsLB 33814218688 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child2643f912a2c9U := rootsExtra2643f912a2c9.flatMap (kidsLU 33814218688 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
