import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra1dcd5e96385f : List ℕ := [63, 4161, 8322, 16644, 33288, 66576, 199728, 258048]
def pricesExtra1dcd5e96385f : List (ℕ × ℕ) := [(3120, 4), (29127, 7), (224694, 8), (220533, 8), (212211, 8), (241338, 8), (208050, 7), (158118, 7), (162279, 8), (2275, 5)]
private theorem sub1dcd5e96385f_0 : localRefute wiresExtra1dcd5e96385f 3120 3 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_1 : localRefute wiresExtra1dcd5e96385f 29127 6 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_2 : localRefute wiresExtra1dcd5e96385f 224694 7 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_3 : localRefute wiresExtra1dcd5e96385f 220533 7 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_4 : localRefute wiresExtra1dcd5e96385f 212211 7 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_5 : localRefute wiresExtra1dcd5e96385f 241338 7 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_6 : localRefute wiresExtra1dcd5e96385f 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_7 : localRefute wiresExtra1dcd5e96385f 158118 6 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_8 : localRefute wiresExtra1dcd5e96385f 162279 7 1 := verifiedCut (by decide +kernel)
private theorem sub1dcd5e96385f_9 : localRefute wiresExtra1dcd5e96385f 2275 4 1 := verifiedCut (by decide +kernel)
theorem validExtra1dcd5e96385f : ∀ p ∈ pricesExtra1dcd5e96385f, localRefute wiresExtra1dcd5e96385f p.1 (p.2-1) 1 := ball_cons sub1dcd5e96385f_0 (ball_cons sub1dcd5e96385f_1 (ball_cons sub1dcd5e96385f_2 (ball_cons sub1dcd5e96385f_3 (ball_cons sub1dcd5e96385f_4 (ball_cons sub1dcd5e96385f_5 (ball_cons sub1dcd5e96385f_6 (ball_cons sub1dcd5e96385f_7 (ball_cons sub1dcd5e96385f_8 (ball_cons sub1dcd5e96385f_9 (ball_nil))))))))))
def wordsExtra1dcd5e96385f := inputWords wiresExtra1dcd5e96385f 262143 83173 pricesExtra1dcd5e96385f
def rootsExtra1dcd5e96385f := initialStates wordsExtra1dcd5e96385f 0xffffffffffffffffffff 0x820820820820820 0x9628e38a28a28e6 10
theorem settingsExtra1dcd5e96385f : checkInputs wiresExtra1dcd5e96385f 262143 83173 178970 0xffffffffffffffffffff 0x820820820820820 0x9628e38a28a28e6 10 pricesExtra1dcd5e96385f wordsExtra1dcd5e96385f = true := by decide +kernel
def child1dcd5e96385fB := rootsExtra1dcd5e96385f.flatMap (kidsLB 262143 0xffffffffffffffffffff 0x820820820820820 9)
def child1dcd5e96385fU := rootsExtra1dcd5e96385f.flatMap (kidsLU 262143 0xffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
