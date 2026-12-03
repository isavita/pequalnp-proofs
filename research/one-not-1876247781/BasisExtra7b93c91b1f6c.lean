import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7b93c91b1f6c : List ℕ := [51, 8322, 66576, 70737, 208896]
def pricesExtra7b93c91b1f6c : List (ℕ × ℕ) := [(203889, 7), (141474, 5), (3315, 6), (145635, 6), (70737, 5), (208050, 7), (2275, 5), (2210, 4), (3120, 4), (79059, 6)]
private theorem sub7b93c91b1f6c_0 : localRefute wiresExtra7b93c91b1f6c 203889 6 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_1 : localRefute wiresExtra7b93c91b1f6c 141474 4 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_2 : localRefute wiresExtra7b93c91b1f6c 3315 5 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_3 : localRefute wiresExtra7b93c91b1f6c 145635 5 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_4 : localRefute wiresExtra7b93c91b1f6c 70737 4 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_5 : localRefute wiresExtra7b93c91b1f6c 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_6 : localRefute wiresExtra7b93c91b1f6c 2275 4 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_7 : localRefute wiresExtra7b93c91b1f6c 2210 3 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_8 : localRefute wiresExtra7b93c91b1f6c 3120 3 1 := verifiedCut (by decide +kernel)
private theorem sub7b93c91b1f6c_9 : localRefute wiresExtra7b93c91b1f6c 79059 5 1 := verifiedCut (by decide +kernel)
theorem validExtra7b93c91b1f6c : ∀ p ∈ pricesExtra7b93c91b1f6c, localRefute wiresExtra7b93c91b1f6c p.1 (p.2-1) 1 := ball_cons sub7b93c91b1f6c_0 (ball_cons sub7b93c91b1f6c_1 (ball_cons sub7b93c91b1f6c_2 (ball_cons sub7b93c91b1f6c_3 (ball_cons sub7b93c91b1f6c_4 (ball_cons sub7b93c91b1f6c_5 (ball_cons sub7b93c91b1f6c_6 (ball_cons sub7b93c91b1f6c_7 (ball_cons sub7b93c91b1f6c_8 (ball_cons sub7b93c91b1f6c_9 (ball_nil))))))))))
def wordsExtra7b93c91b1f6c := inputWords wiresExtra7b93c91b1f6c 212211 66785 pricesExtra7b93c91b1f6c
def rootsExtra7b93c91b1f6c := initialStates wordsExtra7b93c91b1f6c 0xfffffffff 0x820820820820820 0x8a49238638a28e1 8
theorem settingsExtra7b93c91b1f6c : checkInputs wiresExtra7b93c91b1f6c 212211 66785 145426 0xfffffffff 0x820820820820820 0x8a49238638a28e1 8 pricesExtra7b93c91b1f6c wordsExtra7b93c91b1f6c = true := by decide +kernel
def child7b93c91b1f6cB := rootsExtra7b93c91b1f6c.flatMap (kidsLB 212211 0xfffffffff 0x820820820820820 7)
def child7b93c91b1f6cU := rootsExtra7b93c91b1f6c.flatMap (kidsLU 212211 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
