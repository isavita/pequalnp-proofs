import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra1825fc30556f : List ℕ := [3264, 855638016, 1090523201, 2181247106, 17448371216, 54760833024]
def pricesExtra1825fc30556f : List (ℕ × ℕ) := [(208050, 7), (54761045235, 9), (839068850, 8), (212211, 8), (53687299250, 8), (55616679987, 8), (38168312035, 8), (855641331, 8), (54525955250, 8), (54761041971, 7)]
private theorem sub1825fc30556f_0 : localRefute wiresExtra1825fc30556f 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_1 : localRefute wiresExtra1825fc30556f 54761045235 8 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_2 : localRefute wiresExtra1825fc30556f 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_3 : localRefute wiresExtra1825fc30556f 212211 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_4 : localRefute wiresExtra1825fc30556f 53687299250 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_5 : localRefute wiresExtra1825fc30556f 55616679987 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_6 : localRefute wiresExtra1825fc30556f 38168312035 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_7 : localRefute wiresExtra1825fc30556f 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_8 : localRefute wiresExtra1825fc30556f 54525955250 7 1 := verifiedCut (by decide +kernel)
private theorem sub1825fc30556f_9 : localRefute wiresExtra1825fc30556f 54761041971 6 1 := verifiedCut (by decide +kernel)
theorem validExtra1825fc30556f : ∀ p ∈ pricesExtra1825fc30556f, localRefute wiresExtra1825fc30556f p.1 (p.2-1) 1 := ball_cons sub1825fc30556f_0 (ball_cons sub1825fc30556f_1 (ball_cons sub1825fc30556f_2 (ball_cons sub1825fc30556f_3 (ball_cons sub1825fc30556f_4 (ball_cons sub1825fc30556f_5 (ball_cons sub1825fc30556f_6 (ball_cons sub1825fc30556f_7 (ball_cons sub1825fc30556f_8 (ball_cons sub1825fc30556f_9 (ball_nil))))))))))
def wordsExtra1825fc30556f := inputWords wiresExtra1825fc30556f 55616683251 1661011169 pricesExtra1825fc30556f
def rootsExtra1825fc30556f := initialStates wordsExtra1825fc30556f 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28a28a2863 10
theorem settingsExtra1825fc30556f : checkInputs wiresExtra1825fc30556f 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28a28a2863 10 pricesExtra1825fc30556f wordsExtra1825fc30556f = true := by decide +kernel
def child1825fc30556fB := rootsExtra1825fc30556f.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child1825fc30556fU := rootsExtra1825fc30556f.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
