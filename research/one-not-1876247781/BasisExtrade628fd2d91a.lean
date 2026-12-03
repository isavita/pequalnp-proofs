import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrade628fd2d91a : List ℕ := [3264, 855638016, 2181771392, 17452565504, 34905131008, 54760833024]
def pricesExtrade628fd2d91a : List (ℕ × ℕ) := [(323825664, 6), (55630049280, 8), (869219520, 8), (54774414528, 8), (55629843648, 9), (20724921536, 8), (20724920320, 7), (869010624, 8), (53448478720, 8), (323826880, 7)]
private theorem subde628fd2d91a_0 : localRefute wiresExtrade628fd2d91a 323825664 5 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_1 : localRefute wiresExtrade628fd2d91a 55630049280 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_2 : localRefute wiresExtrade628fd2d91a 869219520 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_3 : localRefute wiresExtrade628fd2d91a 54774414528 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_4 : localRefute wiresExtrade628fd2d91a 55629843648 8 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_5 : localRefute wiresExtrade628fd2d91a 20724921536 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_6 : localRefute wiresExtrade628fd2d91a 20724920320 6 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_7 : localRefute wiresExtrade628fd2d91a 869010624 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_8 : localRefute wiresExtrade628fd2d91a 53448478720 7 1 := verifiedCut (by decide +kernel)
private theorem subde628fd2d91a_9 : localRefute wiresExtrade628fd2d91a 323826880 6 1 := verifiedCut (by decide +kernel)
theorem validExtrade628fd2d91a : ∀ p ∈ pricesExtrade628fd2d91a, localRefute wiresExtrade628fd2d91a p.1 (p.2-1) 1 := ball_cons subde628fd2d91a_0 (ball_cons subde628fd2d91a_1 (ball_cons subde628fd2d91a_2 (ball_cons subde628fd2d91a_3 (ball_cons subde628fd2d91a_4 (ball_cons subde628fd2d91a_5 (ball_cons subde628fd2d91a_6 (ball_cons subde628fd2d91a_7 (ball_cons subde628fd2d91a_8 (ball_cons subde628fd2d91a_9 (ball_nil))))))))))
def wordsExtrade628fd2d91a := inputWords wiresExtrade628fd2d91a 55630052544 1673856192 pricesExtrade628fd2d91a
def rootsExtrade628fd2d91a := initialStates wordsExtrade628fd2d91a 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a38a18a28a4 10
theorem settingsExtrade628fd2d91a : checkInputs wiresExtrade628fd2d91a 55630052544 1673856192 53956196352 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28a38a18a28a4 10 pricesExtrade628fd2d91a wordsExtrade628fd2d91a = true := by decide +kernel
def childde628fd2d91aB := rootsExtrade628fd2d91a.flatMap (kidsLB 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childde628fd2d91aU := rootsExtrade628fd2d91a.flatMap (kidsLU 55630052544 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
