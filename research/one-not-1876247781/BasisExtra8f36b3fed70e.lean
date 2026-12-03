import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra8f36b3fed70e : List ℕ := [51, 855638016, 1090523201, 17448373456, 34896742432, 54760833024]
def pricesExtra8f36b3fed70e : List (ℕ × ℕ) := [(839068850, 8), (318846163, 7), (20719939584, 7), (54761045235, 8), (55616683200, 8), (55616679987, 9), (855850227, 8), (855846963, 8), (54526156850, 8), (20719940800, 7)]
private theorem sub8f36b3fed70e_0 : localRefute wiresExtra8f36b3fed70e 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_1 : localRefute wiresExtra8f36b3fed70e 318846163 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_2 : localRefute wiresExtra8f36b3fed70e 20719939584 6 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_3 : localRefute wiresExtra8f36b3fed70e 54761045235 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_4 : localRefute wiresExtra8f36b3fed70e 55616683200 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_5 : localRefute wiresExtra8f36b3fed70e 55616679987 8 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_6 : localRefute wiresExtra8f36b3fed70e 855850227 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_7 : localRefute wiresExtra8f36b3fed70e 855846963 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_8 : localRefute wiresExtra8f36b3fed70e 54526156850 7 1 := verifiedCut (by decide +kernel)
private theorem sub8f36b3fed70e_9 : localRefute wiresExtra8f36b3fed70e 20719940800 6 1 := verifiedCut (by decide +kernel)
theorem validExtra8f36b3fed70e : ∀ p ∈ pricesExtra8f36b3fed70e, localRefute wiresExtra8f36b3fed70e p.1 (p.2-1) 1 := ball_cons sub8f36b3fed70e_0 (ball_cons sub8f36b3fed70e_1 (ball_cons sub8f36b3fed70e_2 (ball_cons sub8f36b3fed70e_3 (ball_cons sub8f36b3fed70e_4 (ball_cons sub8f36b3fed70e_5 (ball_cons sub8f36b3fed70e_6 (ball_cons sub8f36b3fed70e_7 (ball_cons sub8f36b3fed70e_8 (ball_cons sub8f36b3fed70e_9 (ball_nil))))))))))
def wordsExtra8f36b3fed70e := inputWords wiresExtra8f36b3fed70e 55616683251 1661011169 pricesExtra8f36b3fed70e
def rootsExtra8f36b3fed70e := initialStates wordsExtra8f36b3fed70e 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28628a38e2 10
theorem settingsExtra8f36b3fed70e : checkInputs wiresExtra8f36b3fed70e 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28628a38e2 10 pricesExtra8f36b3fed70e wordsExtra8f36b3fed70e = true := by decide +kernel
def child8f36b3fed70eB := rootsExtra8f36b3fed70e.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child8f36b3fed70eU := rootsExtra8f36b3fed70e.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
