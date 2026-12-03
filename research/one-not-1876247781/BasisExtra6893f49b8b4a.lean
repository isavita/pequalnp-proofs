import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra6893f49b8b4a : List ℕ := [3200, 8322, 66576, 204800]
def pricesExtra6893f49b8b4a : List (ℕ × ℕ) := [(3250, 5), (204850, 5), (141474, 5), (199728, 5), (2210, 4), (3120, 4), (196656, 4), (139298, 2)]
private theorem sub6893f49b8b4a_0 : localRefute wiresExtra6893f49b8b4a 3250 4 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_1 : localRefute wiresExtra6893f49b8b4a 204850 4 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_2 : localRefute wiresExtra6893f49b8b4a 141474 4 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_3 : localRefute wiresExtra6893f49b8b4a 199728 4 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_4 : localRefute wiresExtra6893f49b8b4a 2210 3 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_5 : localRefute wiresExtra6893f49b8b4a 3120 3 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_6 : localRefute wiresExtra6893f49b8b4a 196656 3 1 := verifiedCut (by decide +kernel)
private theorem sub6893f49b8b4a_7 : localRefute wiresExtra6893f49b8b4a 139298 1 1 := verifiedCut (by decide +kernel)
theorem validExtra6893f49b8b4a : ∀ p ∈ pricesExtra6893f49b8b4a, localRefute wiresExtra6893f49b8b4a p.1 (p.2-1) 1 := ball_cons sub6893f49b8b4a_0 (ball_cons sub6893f49b8b4a_1 (ball_cons sub6893f49b8b4a_2 (ball_cons sub6893f49b8b4a_3 (ball_cons sub6893f49b8b4a_4 (ball_cons sub6893f49b8b4a_5 (ball_cons sub6893f49b8b4a_6 (ball_cons sub6893f49b8b4a_7 (ball_nil))))))))
def wordsExtra6893f49b8b4a := inputWords wiresExtra6893f49b8b4a 208050 66720 pricesExtra6893f49b8b4a
def rootsExtra6893f49b8b4a := initialStates wordsExtra6893f49b8b4a 0xfffff 0x820820820820 0x9638e38a28a2 7
theorem settingsExtra6893f49b8b4a : checkInputs wiresExtra6893f49b8b4a 208050 66720 141330 0xfffff 0x820820820820 0x9638e38a28a2 7 pricesExtra6893f49b8b4a wordsExtra6893f49b8b4a = true := by decide +kernel
def child6893f49b8b4aB := rootsExtra6893f49b8b4a.flatMap (kidsLB 208050 0xfffff 0x820820820820 6)
def child6893f49b8b4aU := rootsExtra6893f49b8b4a.flatMap (kidsLU 208050 0xfffff 0x820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
