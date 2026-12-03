import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra194a18f8740a : List ℕ := [59, 3776, 241664, 34087042, 136348168, 272696336, 545392672, 989855744]
def pricesExtra194a18f8740a : List (ℕ × ℕ) := [(323825664, 7), (426086425, 8), (869010624, 8), (460064448, 8), (426086400, 7), (323825683, 8), (869219520, 9), (460173312, 8), (323826880, 8), (1005326016, 9)]
private theorem sub194a18f8740a_0 : localRefute wiresExtra194a18f8740a 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_1 : localRefute wiresExtra194a18f8740a 426086425 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_2 : localRefute wiresExtra194a18f8740a 869010624 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_3 : localRefute wiresExtra194a18f8740a 460064448 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_4 : localRefute wiresExtra194a18f8740a 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_5 : localRefute wiresExtra194a18f8740a 323825683 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_6 : localRefute wiresExtra194a18f8740a 869219520 8 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_7 : localRefute wiresExtra194a18f8740a 460173312 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_8 : localRefute wiresExtra194a18f8740a 323826880 7 1 := verifiedCut (by decide +kernel)
private theorem sub194a18f8740a_9 : localRefute wiresExtra194a18f8740a 1005326016 8 1 := verifiedCut (by decide +kernel)
theorem validExtra194a18f8740a : ∀ p ∈ pricesExtra194a18f8740a, localRefute wiresExtra194a18f8740a p.1 (p.2-1) 1 := ball_cons sub194a18f8740a_0 (ball_cons sub194a18f8740a_1 (ball_cons sub194a18f8740a_2 (ball_cons sub194a18f8740a_3 (ball_cons sub194a18f8740a_4 (ball_cons sub194a18f8740a_5 (ball_cons sub194a18f8740a_6 (ball_cons sub194a18f8740a_7 (ball_cons sub194a18f8740a_8 (ball_cons sub194a18f8740a_9 (ball_nil))))))))))
def wordsExtra194a18f8740a := inputWords wiresExtra194a18f8740a 1005567739 734332129 pricesExtra194a18f8740a
def rootsExtra194a18f8740a := initialStates wordsExtra194a18f8740a 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a38e28e48e38e4 11
theorem settingsExtra194a18f8740a : checkInputs wiresExtra194a18f8740a 1005567739 734332129 271235610 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a38e28e48e38e4 11 pricesExtra194a18f8740a wordsExtra194a18f8740a = true := by decide +kernel
def child194a18f8740aB := rootsExtra194a18f8740a.flatMap (kidsLB 1005567739 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def child194a18f8740aU := rootsExtra194a18f8740a.flatMap (kidsLU 1005567739 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
end PEqualNP.Outside.V_meta_124687__k15
