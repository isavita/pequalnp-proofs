import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraa2bce6e3cd55 : List ℕ := [94208, 6029312, 385875968, 2181570560, 4363141120, 17452564480, 24696061952]
def pricesExtraa2bce6e3cd55 : List (ℕ × ℕ) := [(22900985856, 7), (25082032128, 8), (323825664, 6), (5370040320, 5), (25087967232, 7), (20401172480, 5), (357912576, 6), (24702185472, 7), (7635496960, 7), (285282304, 4)]
private theorem suba2bce6e3cd55_0 : localRefute wiresExtraa2bce6e3cd55 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_1 : localRefute wiresExtraa2bce6e3cd55 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_2 : localRefute wiresExtraa2bce6e3cd55 323825664 5 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_3 : localRefute wiresExtraa2bce6e3cd55 5370040320 4 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_4 : localRefute wiresExtraa2bce6e3cd55 25087967232 6 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_5 : localRefute wiresExtraa2bce6e3cd55 20401172480 4 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_6 : localRefute wiresExtraa2bce6e3cd55 357912576 5 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_7 : localRefute wiresExtraa2bce6e3cd55 24702185472 6 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_8 : localRefute wiresExtraa2bce6e3cd55 7635496960 6 1 := verifiedCut (by decide +kernel)
private theorem suba2bce6e3cd55_9 : localRefute wiresExtraa2bce6e3cd55 285282304 3 1 := verifiedCut (by decide +kernel)
theorem validExtraa2bce6e3cd55 : ∀ p ∈ pricesExtraa2bce6e3cd55, localRefute wiresExtraa2bce6e3cd55 p.1 (p.2-1) 1 := ball_cons suba2bce6e3cd55_0 (ball_cons suba2bce6e3cd55_1 (ball_cons suba2bce6e3cd55_2 (ball_cons suba2bce6e3cd55_3 (ball_cons suba2bce6e3cd55_4 (ball_cons suba2bce6e3cd55_5 (ball_cons suba2bce6e3cd55_6 (ball_cons suba2bce6e3cd55_7 (ball_cons suba2bce6e3cd55_8 (ball_cons suba2bce6e3cd55_9 (ball_nil))))))))))
def wordsExtraa2bce6e3cd55 := inputWords wiresExtraa2bce6e3cd55 25088061440 1196769280 pricesExtraa2bce6e3cd55
def rootsExtraa2bce6e3cd55 := initialStates wordsExtraa2bce6e3cd55 0x7fffffffffffffff 0x820820820820820 0x9628a3922923862 9
theorem settingsExtraa2bce6e3cd55 : checkInputs wiresExtraa2bce6e3cd55 25088061440 1196769280 23891292160 0x7fffffffffffffff 0x820820820820820 0x9628a3922923862 9 pricesExtraa2bce6e3cd55 wordsExtraa2bce6e3cd55 = true := by decide +kernel
def childa2bce6e3cd55B := rootsExtraa2bce6e3cd55.flatMap (kidsLB 25088061440 0x7fffffffffffffff 0x820820820820820 8)
def childa2bce6e3cd55U := rootsExtraa2bce6e3cd55.flatMap (kidsLU 25088061440 0x7fffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
