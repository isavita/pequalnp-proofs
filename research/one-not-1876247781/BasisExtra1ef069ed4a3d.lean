import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra1ef069ed4a3d : List ℕ := [3264, 208896, 13369344, 855638016, 2181570688, 17452565504, 34905131008, 54760833024]
def pricesExtra1ef069ed4a3d : List (ℕ × ℕ) := [(20401172480, 5), (323825664, 6), (822287424, 6), (55616683200, 8), (55630049280, 8), (52626395136, 6), (869219520, 8), (37590141120, 6), (54774414528, 8), (55629843648, 8)]
private theorem sub1ef069ed4a3d_0 : localRefute wiresExtra1ef069ed4a3d 20401172480 4 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_1 : localRefute wiresExtra1ef069ed4a3d 323825664 5 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_2 : localRefute wiresExtra1ef069ed4a3d 822287424 5 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_3 : localRefute wiresExtra1ef069ed4a3d 55616683200 7 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_4 : localRefute wiresExtra1ef069ed4a3d 55630049280 7 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_5 : localRefute wiresExtra1ef069ed4a3d 52626395136 5 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_6 : localRefute wiresExtra1ef069ed4a3d 869219520 7 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_7 : localRefute wiresExtra1ef069ed4a3d 37590141120 5 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_8 : localRefute wiresExtra1ef069ed4a3d 54774414528 7 1 := verifiedCut (by decide +kernel)
private theorem sub1ef069ed4a3d_9 : localRefute wiresExtra1ef069ed4a3d 55629843648 7 1 := verifiedCut (by decide +kernel)
theorem validExtra1ef069ed4a3d : ∀ p ∈ pricesExtra1ef069ed4a3d, localRefute wiresExtra1ef069ed4a3d p.1 (p.2-1) 1 := ball_cons sub1ef069ed4a3d_0 (ball_cons sub1ef069ed4a3d_1 (ball_cons sub1ef069ed4a3d_2 (ball_cons sub1ef069ed4a3d_3 (ball_cons sub1ef069ed4a3d_4 (ball_cons sub1ef069ed4a3d_5 (ball_cons sub1ef069ed4a3d_6 (ball_cons sub1ef069ed4a3d_7 (ball_cons sub1ef069ed4a3d_8 (ball_cons sub1ef069ed4a3d_9 (ball_nil))))))))))
def wordsExtra1ef069ed4a3d := inputWords wiresExtra1ef069ed4a3d 55630052544 1673856192 pricesExtra1ef069ed4a3d
def rootsExtra1ef069ed4a3d := initialStates wordsExtra1ef069ed4a3d 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a29229228a4925 10
theorem settingsExtra1ef069ed4a3d : checkInputs wiresExtra1ef069ed4a3d 55630052544 1673856192 53956196352 0x7ffffffffffffffffffffffff 0x820820820820820 0x8a29229228a4925 10 pricesExtra1ef069ed4a3d wordsExtra1ef069ed4a3d = true := by decide +kernel
def child1ef069ed4a3dB := rootsExtra1ef069ed4a3d.flatMap (kidsLB 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child1ef069ed4a3dU := rootsExtra1ef069ed4a3d.flatMap (kidsLU 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
