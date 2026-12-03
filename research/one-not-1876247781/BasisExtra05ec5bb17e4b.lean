import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra05ec5bb17e4b : List ℕ := [208896, 855638016, 1090523200, 2181046400, 17448371200, 54760833024]
def pricesExtra05ec5bb17e4b : List (ℕ × ℕ) := [(53435636800, 7), (54526160000, 7), (805309440, 4), (55616474304, 7), (855850176, 7), (54761045184, 7), (855641280, 6), (822287424, 6), (839068800, 6), (53435436096, 6)]
private theorem sub05ec5bb17e4b_0 : localRefute wiresExtra05ec5bb17e4b 53435636800 6 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_1 : localRefute wiresExtra05ec5bb17e4b 54526160000 6 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_2 : localRefute wiresExtra05ec5bb17e4b 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_3 : localRefute wiresExtra05ec5bb17e4b 55616474304 6 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_4 : localRefute wiresExtra05ec5bb17e4b 855850176 6 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_5 : localRefute wiresExtra05ec5bb17e4b 54761045184 6 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_6 : localRefute wiresExtra05ec5bb17e4b 855641280 5 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_7 : localRefute wiresExtra05ec5bb17e4b 822287424 5 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_8 : localRefute wiresExtra05ec5bb17e4b 839068800 5 1 := verifiedCut (by decide +kernel)
private theorem sub05ec5bb17e4b_9 : localRefute wiresExtra05ec5bb17e4b 53435436096 5 1 := verifiedCut (by decide +kernel)
theorem validExtra05ec5bb17e4b : ∀ p ∈ pricesExtra05ec5bb17e4b, localRefute wiresExtra05ec5bb17e4b p.1 (p.2-1) 1 := ball_cons sub05ec5bb17e4b_0 (ball_cons sub05ec5bb17e4b_1 (ball_cons sub05ec5bb17e4b_2 (ball_cons sub05ec5bb17e4b_3 (ball_cons sub05ec5bb17e4b_4 (ball_cons sub05ec5bb17e4b_5 (ball_cons sub05ec5bb17e4b_6 (ball_cons sub05ec5bb17e4b_7 (ball_cons sub05ec5bb17e4b_8 (ball_cons sub05ec5bb17e4b_9 (ball_nil))))))))))
def wordsExtra05ec5bb17e4b := inputWords wiresExtra05ec5bb17e4b 55616683200 1661011136 pricesExtra05ec5bb17e4b
def rootsExtra05ec5bb17e4b := initialStates wordsExtra05ec5bb17e4b 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a58a2 9
theorem settingsExtra05ec5bb17e4b : checkInputs wiresExtra05ec5bb17e4b 55616683200 1661011136 53955672064 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a58a2 9 pricesExtra05ec5bb17e4b wordsExtra05ec5bb17e4b = true := by decide +kernel
def child05ec5bb17e4bB := rootsExtra05ec5bb17e4b.flatMap (kidsLB 55616683200 0xffffffffffffffff 0x820820820820820 8)
def child05ec5bb17e4bU := rootsExtra05ec5bb17e4b.flatMap (kidsLU 55616683200 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
