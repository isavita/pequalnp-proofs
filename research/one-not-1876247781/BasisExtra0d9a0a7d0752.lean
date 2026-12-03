import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra0d9a0a7d0752 : List ℕ := [23, 94208, 2533367810, 4362092548, 17448370192, 24696061952]
def pricesExtra0d9a0a7d0752 : List (ℕ × ℕ) := [(25082032128, 8), (7633661959, 8), (318844947, 6), (22548664341, 7), (7633661952, 6), (20719939584, 6), (385970199, 7), (20719939603, 7), (22900985856, 7), (24696156183, 8)]
private theorem sub0d9a0a7d0752_0 : localRefute wiresExtra0d9a0a7d0752 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_1 : localRefute wiresExtra0d9a0a7d0752 7633661959 7 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_2 : localRefute wiresExtra0d9a0a7d0752 318844947 5 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_3 : localRefute wiresExtra0d9a0a7d0752 22548664341 6 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_4 : localRefute wiresExtra0d9a0a7d0752 7633661952 5 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_5 : localRefute wiresExtra0d9a0a7d0752 20719939584 5 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_6 : localRefute wiresExtra0d9a0a7d0752 385970199 6 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_7 : localRefute wiresExtra0d9a0a7d0752 20719939603 6 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_8 : localRefute wiresExtra0d9a0a7d0752 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem sub0d9a0a7d0752_9 : localRefute wiresExtra0d9a0a7d0752 24696156183 7 1 := verifiedCut (by decide +kernel)
theorem validExtra0d9a0a7d0752 : ∀ p ∈ pricesExtra0d9a0a7d0752, localRefute wiresExtra0d9a0a7d0752 p.1 (p.2-1) 1 := ball_cons sub0d9a0a7d0752_0 (ball_cons sub0d9a0a7d0752_1 (ball_cons sub0d9a0a7d0752_2 (ball_cons sub0d9a0a7d0752_3 (ball_cons sub0d9a0a7d0752_4 (ball_cons sub0d9a0a7d0752_5 (ball_cons sub0d9a0a7d0752_6 (ball_cons sub0d9a0a7d0752_7 (ball_cons sub0d9a0a7d0752_8 (ball_cons sub0d9a0a7d0752_9 (ball_nil))))))))))
def wordsExtra0d9a0a7d0752 := inputWords wiresExtra0d9a0a7d0752 25082032151 1191264261 pricesExtra0d9a0a7d0752
def rootsExtra0d9a0a7d0752 := initialStates wordsExtra0d9a0a7d0752 0xffffffffffffffff 0x820820820820820 0x8628a28e38a3861 9
theorem settingsExtra0d9a0a7d0752 : checkInputs wiresExtra0d9a0a7d0752 25082032151 1191264261 23890767890 0xffffffffffffffff 0x820820820820820 0x8628a28e38a3861 9 pricesExtra0d9a0a7d0752 wordsExtra0d9a0a7d0752 = true := by decide +kernel
def child0d9a0a7d0752B := rootsExtra0d9a0a7d0752.flatMap (kidsLB 25082032151 0xffffffffffffffff 0x820820820820820 8)
def child0d9a0a7d0752U := rootsExtra0d9a0a7d0752.flatMap (kidsLU 25082032151 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
