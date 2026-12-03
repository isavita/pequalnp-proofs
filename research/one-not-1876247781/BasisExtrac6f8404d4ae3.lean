import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac6f8404d4ae3 : List ℕ := [221184, 905969664, 2181046400, 17448371200, 34896743808]
def pricesExtrac6f8404d4ae3 : List (ℕ × ℕ) := [(56707206400, 7), (23991510400, 8), (906194304, 8), (40802347392, 5), (58888249344, 7), (41439881600, 6), (57982283136, 6), (872631552, 6), (23991508992, 6), (56707203072, 6)]
private theorem subc6f8404d4ae3_0 : localRefute wiresExtrac6f8404d4ae3 56707206400 6 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_1 : localRefute wiresExtrac6f8404d4ae3 23991510400 7 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_2 : localRefute wiresExtrac6f8404d4ae3 906194304 7 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_3 : localRefute wiresExtrac6f8404d4ae3 40802347392 4 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_4 : localRefute wiresExtrac6f8404d4ae3 58888249344 6 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_5 : localRefute wiresExtrac6f8404d4ae3 41439881600 5 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_6 : localRefute wiresExtrac6f8404d4ae3 57982283136 5 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_7 : localRefute wiresExtrac6f8404d4ae3 872631552 5 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_8 : localRefute wiresExtrac6f8404d4ae3 23991508992 5 1 := verifiedCut (by decide +kernel)
private theorem subc6f8404d4ae3_9 : localRefute wiresExtrac6f8404d4ae3 56707203072 5 1 := verifiedCut (by decide +kernel)
theorem validExtrac6f8404d4ae3 : ∀ p ∈ pricesExtrac6f8404d4ae3, localRefute wiresExtrac6f8404d4ae3 p.1 (p.2-1) 1 := ball_cons subc6f8404d4ae3_0 (ball_cons subc6f8404d4ae3_1 (ball_cons subc6f8404d4ae3_2 (ball_cons subc6f8404d4ae3_3 (ball_cons subc6f8404d4ae3_4 (ball_cons subc6f8404d4ae3_5 (ball_cons subc6f8404d4ae3_6 (ball_cons subc6f8404d4ae3_7 (ball_cons subc6f8404d4ae3_8 (ball_cons subc6f8404d4ae3_9 (ball_nil))))))))))
def wordsExtrac6f8404d4ae3 := inputWords wiresExtrac6f8404d4ae3 58888252800 637617280 pricesExtrac6f8404d4ae3
def rootsExtrac6f8404d4ae3 := initialStates wordsExtrac6f8404d4ae3 0x7fffffffffffffff 0x820820820820820 0x8e38e38e2921862 9
theorem settingsExtrac6f8404d4ae3 : checkInputs wiresExtrac6f8404d4ae3 58888252800 637617280 58250635520 0x7fffffffffffffff 0x820820820820820 0x8e38e38e2921862 9 pricesExtrac6f8404d4ae3 wordsExtrac6f8404d4ae3 = true := by decide +kernel
def childc6f8404d4ae3B := rootsExtrac6f8404d4ae3.flatMap (kidsLB 58888252800 0x7fffffffffffffff 0x820820820820820 8)
def childc6f8404d4ae3U := rootsExtrac6f8404d4ae3.flatMap (kidsLU 58888252800 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
