import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra76b99d218c3e : List ℕ := [208896, 855638016, 2181570562, 17452564496, 34905129011, 54760833024]
def pricesExtra76b99d218c3e : List (ℕ × ℕ) := [(52626395185, 8), (323825664, 7), (869216307, 8), (55629840435, 8), (55630049280, 9), (20724920339, 9), (54774411315, 8), (53448478720, 8), (323825683, 8), (20724920320, 8)]
private theorem sub76b99d218c3e_0 : localRefute wiresExtra76b99d218c3e 52626395185 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_1 : localRefute wiresExtra76b99d218c3e 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_2 : localRefute wiresExtra76b99d218c3e 869216307 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_3 : localRefute wiresExtra76b99d218c3e 55629840435 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_4 : localRefute wiresExtra76b99d218c3e 55630049280 8 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_5 : localRefute wiresExtra76b99d218c3e 20724920339 8 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_6 : localRefute wiresExtra76b99d218c3e 54774411315 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_7 : localRefute wiresExtra76b99d218c3e 53448478720 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_8 : localRefute wiresExtra76b99d218c3e 323825683 7 1 := verifiedCut (by decide +kernel)
private theorem sub76b99d218c3e_9 : localRefute wiresExtra76b99d218c3e 20724920320 7 1 := verifiedCut (by decide +kernel)
theorem validExtra76b99d218c3e : ∀ p ∈ pricesExtra76b99d218c3e, localRefute wiresExtra76b99d218c3e p.1 (p.2-1) 1 := ball_cons sub76b99d218c3e_0 (ball_cons sub76b99d218c3e_1 (ball_cons sub76b99d218c3e_2 (ball_cons sub76b99d218c3e_3 (ball_cons sub76b99d218c3e_4 (ball_cons sub76b99d218c3e_5 (ball_cons sub76b99d218c3e_6 (ball_cons sub76b99d218c3e_7 (ball_cons sub76b99d218c3e_8 (ball_cons sub76b99d218c3e_9 (ball_nil))))))))))
def wordsExtra76b99d218c3e := inputWords wiresExtra76b99d218c3e 55630049331 1673855009 pricesExtra76b99d218c3e
def rootsExtra76b99d218c3e := initialStates wordsExtra76b99d218c3e 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a28e2 10
theorem settingsExtra76b99d218c3e : checkInputs wiresExtra76b99d218c3e 55630049331 1673855009 53956194322 0xfffffffffffffffffffffffff 0x820820820820820 0x8a28a28618a28e2 10 pricesExtra76b99d218c3e wordsExtra76b99d218c3e = true := by decide +kernel
def child76b99d218c3eB := rootsExtra76b99d218c3e.flatMap (kidsLB 55630049331 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child76b99d218c3eU := rootsExtra76b99d218c3e.flatMap (kidsLU 55630049331 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
