import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtracb6efe18753b : List ℕ := [3264, 855638016, 1103888449, 2181562498, 17452499984, 54760833024]
def pricesExtracb6efe18753b : List (ℕ × ℕ) := [(13372659, 8), (838864050, 7), (38177343715, 8), (53700201650, 8), (55616474355, 9), (869010675, 8), (54774205683, 8), (37590141155, 7), (13110450, 7), (851971250, 8)]
private theorem subcb6efe18753b_0 : localRefute wiresExtracb6efe18753b 13372659 7 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_1 : localRefute wiresExtracb6efe18753b 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_2 : localRefute wiresExtracb6efe18753b 38177343715 7 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_3 : localRefute wiresExtracb6efe18753b 53700201650 7 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_4 : localRefute wiresExtracb6efe18753b 55616474355 8 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_5 : localRefute wiresExtracb6efe18753b 869010675 7 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_6 : localRefute wiresExtracb6efe18753b 54774205683 7 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_7 : localRefute wiresExtracb6efe18753b 37590141155 6 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_8 : localRefute wiresExtracb6efe18753b 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subcb6efe18753b_9 : localRefute wiresExtracb6efe18753b 851971250 7 1 := verifiedCut (by decide +kernel)
theorem validExtracb6efe18753b : ∀ p ∈ pricesExtracb6efe18753b, localRefute wiresExtracb6efe18753b p.1 (p.2-1) 1 := ball_cons subcb6efe18753b_0 (ball_cons subcb6efe18753b_1 (ball_cons subcb6efe18753b_2 (ball_cons subcb6efe18753b_3 (ball_cons subcb6efe18753b_4 (ball_cons subcb6efe18753b_5 (ball_cons subcb6efe18753b_6 (ball_cons subcb6efe18753b_7 (ball_cons subcb6efe18753b_8 (ball_cons subcb6efe18753b_9 (ball_nil))))))))))
def wordsExtracb6efe18753b := inputWords wiresExtracb6efe18753b 55629843699 1673790689 pricesExtracb6efe18753b
def rootsExtracb6efe18753b := initialStates wordsExtracb6efe18753b 0xffffffffffffffffffffffff 0x820820820820820 0x8a38e28a18a28e2 10
theorem settingsExtracb6efe18753b : checkInputs wiresExtracb6efe18753b 55629843699 1673790689 53956053010 0xffffffffffffffffffffffff 0x820820820820820 0x8a38e28a18a28e2 10 pricesExtracb6efe18753b wordsExtracb6efe18753b = true := by decide +kernel
def childcb6efe18753bB := rootsExtracb6efe18753b.flatMap (kidsLB 55629843699 0xffffffffffffffffffffffff 0x820820820820820 9)
def childcb6efe18753bU := rootsExtracb6efe18753b.flatMap (kidsLU 55629843699 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
