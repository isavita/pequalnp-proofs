import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2eb157593967 : List ℕ := [3008, 1073745985, 4294983940, 8589967919, 34359871520, 50465865728]
def pricesExtra2eb157593967 : List (ℕ × ℕ) := [(191406, 8), (16106189775, 9), (7516221888, 7), (46171077355, 8), (41876093415, 9), (62415, 7), (49392315310, 8), (162279, 8), (40802347430, 8), (158118, 7)]
private theorem sub2eb157593967_0 : localRefute wiresExtra2eb157593967 191406 7 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_1 : localRefute wiresExtra2eb157593967 16106189775 8 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_2 : localRefute wiresExtra2eb157593967 7516221888 6 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_3 : localRefute wiresExtra2eb157593967 46171077355 7 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_4 : localRefute wiresExtra2eb157593967 41876093415 8 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_5 : localRefute wiresExtra2eb157593967 62415 6 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_6 : localRefute wiresExtra2eb157593967 49392315310 7 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_7 : localRefute wiresExtra2eb157593967 162279 7 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_8 : localRefute wiresExtra2eb157593967 40802347430 7 1 := verifiedCut (by decide +kernel)
private theorem sub2eb157593967_9 : localRefute wiresExtra2eb157593967 158118 6 1 := verifiedCut (by decide +kernel)
theorem validExtra2eb157593967 : ∀ p ∈ pricesExtra2eb157593967, localRefute wiresExtra2eb157593967 p.1 (p.2-1) 1 := ball_cons sub2eb157593967_0 (ball_cons sub2eb157593967_1 (ball_cons sub2eb157593967_2 (ball_cons sub2eb157593967_3 (ball_cons sub2eb157593967_4 (ball_cons sub2eb157593967_5 (ball_cons sub2eb157593967_6 (ball_cons sub2eb157593967_7 (ball_cons sub2eb157593967_8 (ball_cons sub2eb157593967_9 (ball_nil))))))))))
def wordsExtra2eb157593967 := inputWords wiresExtra2eb157593967 50466061295 1073758437 pricesExtra2eb157593967
def rootsExtra2eb157593967 := initialStates wordsExtra2eb157593967 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a28e18a3862 10
theorem settingsExtra2eb157593967 : checkInputs wiresExtra2eb157593967 50466061295 1073758437 49392302858 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a28e18a3862 10 pricesExtra2eb157593967 wordsExtra2eb157593967 = true := by decide +kernel
def child2eb157593967B := rootsExtra2eb157593967.flatMap (kidsLB 50466061295 0x7ffffffffffffffffffffff 0x820820820820820 9)
def child2eb157593967U := rootsExtra2eb157593967.flatMap (kidsLU 50466061295 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
