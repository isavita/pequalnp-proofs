import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraecd11cd8b612 : List ℕ := [3776, 241664, 1073745985, 2147491970, 8589971144, 17179935760, 63350767616]
def pricesExtraecd11cd8b612 : List (ℕ × ℕ) := [(208050, 8), (241338, 8), (52613550129, 6), (62277263418, 7), (61203521145, 8), (229432, 5), (203889, 7), (37581109475, 8), (62277267130, 8), (54761041971, 7)]
private theorem subecd11cd8b612_0 : localRefute wiresExtraecd11cd8b612 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_1 : localRefute wiresExtraecd11cd8b612 241338 7 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_2 : localRefute wiresExtraecd11cd8b612 52613550129 5 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_3 : localRefute wiresExtraecd11cd8b612 62277263418 6 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_4 : localRefute wiresExtraecd11cd8b612 61203521145 7 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_5 : localRefute wiresExtraecd11cd8b612 229432 4 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_6 : localRefute wiresExtraecd11cd8b612 203889 6 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_7 : localRefute wiresExtraecd11cd8b612 37581109475 7 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_8 : localRefute wiresExtraecd11cd8b612 62277267130 7 1 := verifiedCut (by decide +kernel)
private theorem subecd11cd8b612_9 : localRefute wiresExtraecd11cd8b612 54761041971 6 1 := verifiedCut (by decide +kernel)
theorem validExtraecd11cd8b612 : ∀ p ∈ pricesExtraecd11cd8b612, localRefute wiresExtraecd11cd8b612 p.1 (p.2-1) 1 := ball_cons subecd11cd8b612_0 (ball_cons subecd11cd8b612_1 (ball_cons subecd11cd8b612_2 (ball_cons subecd11cd8b612_3 (ball_cons subecd11cd8b612_4 (ball_cons subecd11cd8b612_5 (ball_cons subecd11cd8b612_6 (ball_cons subecd11cd8b612_7 (ball_cons subecd11cd8b612_8 (ball_cons subecd11cd8b612_9 (ball_nil))))))))))
def wordsExtraecd11cd8b612 := inputWords wiresExtraecd11cd8b612 63351013115 1073808609 pricesExtraecd11cd8b612
def rootsExtraecd11cd8b612 := initialStates wordsExtraecd11cd8b612 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a39628e48a2 10
theorem settingsExtraecd11cd8b612 : checkInputs wiresExtraecd11cd8b612 63351013115 1073808609 62277204506 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a39628e48a2 10 pricesExtraecd11cd8b612 wordsExtraecd11cd8b612 = true := by decide +kernel
def childecd11cd8b612B := rootsExtraecd11cd8b612.flatMap (kidsLB 63351013115 0x7ffffffffffffffffffffff 0x820820820820820 9)
def childecd11cd8b612U := rootsExtraecd11cd8b612.flatMap (kidsLU 63351013115 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
