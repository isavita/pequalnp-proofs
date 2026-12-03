import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraccbbab6391c1 : List ℕ := [3264, 208896, 1090523201, 2181046402, 17448371216, 18035573776, 54760833024]
def pricesExtraccbbab6391c1 : List (ℕ × ℕ) := [(838864050, 7), (37581109475, 8), (855850227, 9), (208050, 8), (54526160050, 9), (839068850, 8), (855641331, 8), (54525955250, 8), (55616679987, 8), (52613553265, 8)]
private theorem subccbbab6391c1_0 : localRefute wiresExtraccbbab6391c1 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_1 : localRefute wiresExtraccbbab6391c1 37581109475 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_2 : localRefute wiresExtraccbbab6391c1 855850227 8 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_3 : localRefute wiresExtraccbbab6391c1 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_4 : localRefute wiresExtraccbbab6391c1 54526160050 8 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_5 : localRefute wiresExtraccbbab6391c1 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_6 : localRefute wiresExtraccbbab6391c1 855641331 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_7 : localRefute wiresExtraccbbab6391c1 54525955250 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_8 : localRefute wiresExtraccbbab6391c1 55616679987 7 1 := verifiedCut (by decide +kernel)
private theorem subccbbab6391c1_9 : localRefute wiresExtraccbbab6391c1 52613553265 7 1 := verifiedCut (by decide +kernel)
theorem validExtraccbbab6391c1 : ∀ p ∈ pricesExtraccbbab6391c1, localRefute wiresExtraccbbab6391c1 p.1 (p.2-1) 1 := ball_cons subccbbab6391c1_0 (ball_cons subccbbab6391c1_1 (ball_cons subccbbab6391c1_2 (ball_cons subccbbab6391c1_3 (ball_cons subccbbab6391c1_4 (ball_cons subccbbab6391c1_5 (ball_cons subccbbab6391c1_6 (ball_cons subccbbab6391c1_7 (ball_cons subccbbab6391c1_8 (ball_cons subccbbab6391c1_9 (ball_nil))))))))))
def wordsExtraccbbab6391c1 := inputWords wiresExtraccbbab6391c1 55616683251 1661011169 pricesExtraccbbab6391c1
def rootsExtraccbbab6391c1 := initialStates wordsExtraccbbab6391c1 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a18a18a3 10
theorem settingsExtraccbbab6391c1 : checkInputs wiresExtraccbbab6391c1 55616683251 1661011169 53955672082 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28a18a18a3 10 pricesExtraccbbab6391c1 wordsExtraccbbab6391c1 = true := by decide +kernel
def childccbbab6391c1B := rootsExtraccbbab6391c1.flatMap (kidsLB 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childccbbab6391c1U := rootsExtraccbbab6391c1.flatMap (kidsLU 55616683251 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
