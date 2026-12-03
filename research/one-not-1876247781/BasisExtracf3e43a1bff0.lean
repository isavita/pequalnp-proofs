import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracf3e43a1bff0 : List ℕ := [3776, 241664, 1074008128, 2148249728, 17184130048, 34368260096, 63350767616]
def pricesExtracf3e43a1bff0 : List (ℕ × ℕ) := [(63366237888, 8), (11451072, 7), (62292471424, 8), (61218459648, 8), (46182349504, 8), (62292233856, 7), (15711936, 8), (28998219456, 7), (8915072, 4), (54774414528, 8)]
private theorem subcf3e43a1bff0_0 : localRefute wiresExtracf3e43a1bff0 63366237888 7 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_1 : localRefute wiresExtracf3e43a1bff0 11451072 6 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_2 : localRefute wiresExtracf3e43a1bff0 62292471424 7 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_3 : localRefute wiresExtracf3e43a1bff0 61218459648 7 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_4 : localRefute wiresExtracf3e43a1bff0 46182349504 7 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_5 : localRefute wiresExtracf3e43a1bff0 62292233856 6 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_6 : localRefute wiresExtracf3e43a1bff0 15711936 7 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_7 : localRefute wiresExtracf3e43a1bff0 28998219456 6 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_8 : localRefute wiresExtracf3e43a1bff0 8915072 3 1 := verifiedCut (by decide +kernel)
private theorem subcf3e43a1bff0_9 : localRefute wiresExtracf3e43a1bff0 54774414528 7 1 := verifiedCut (by decide +kernel)
theorem validExtracf3e43a1bff0 : ∀ p ∈ pricesExtracf3e43a1bff0, localRefute wiresExtracf3e43a1bff0 p.1 (p.2-1) 1 := ball_cons subcf3e43a1bff0_0 (ball_cons subcf3e43a1bff0_1 (ball_cons subcf3e43a1bff0_2 (ball_cons subcf3e43a1bff0_3 (ball_cons subcf3e43a1bff0_4 (ball_cons subcf3e43a1bff0_5 (ball_cons subcf3e43a1bff0_6 (ball_cons subcf3e43a1bff0_7 (ball_cons subcf3e43a1bff0_8 (ball_cons subcf3e43a1bff0_9 (ball_nil))))))))))
def wordsExtracf3e43a1bff0 := inputWords wiresExtracf3e43a1bff0 63366479552 1086653632 pricesExtracf3e43a1bff0
def rootsExtracf3e43a1bff0 := initialStates wordsExtracf3e43a1bff0 0xffffffffffffffffffffffff 0x820820820820820 0x8a68e28e28a28e2 10
theorem settingsExtracf3e43a1bff0 : checkInputs wiresExtracf3e43a1bff0 63366479552 1086653632 62279825920 0xffffffffffffffffffffffff 0x820820820820820 0x8a68e28e28a28e2 10 pricesExtracf3e43a1bff0 wordsExtracf3e43a1bff0 = true := by decide +kernel
def childcf3e43a1bff0B := rootsExtracf3e43a1bff0.flatMap (kidsLB 63366479552 0xffffffffffffffffffffffff 0x820820820820820 9)
def childcf3e43a1bff0U := rootsExtracf3e43a1bff0.flatMap (kidsLU 63366479552 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
