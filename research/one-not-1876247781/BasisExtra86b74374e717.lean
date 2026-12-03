import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra86b74374e717 : List ℕ := [51, 208896, 2181570562, 17452564496, 35223896096, 54760833024]
def pricesExtra86b74374e717 : List (ℕ × ℕ) := [(53448478720, 8), (55629840384, 8), (869216256, 8), (323825683, 8), (20724920320, 8), (52626395185, 8), (55630049280, 8), (869216307, 8), (55629840435, 8), (323825664, 7)]
private theorem sub86b74374e717_0 : localRefute wiresExtra86b74374e717 53448478720 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_1 : localRefute wiresExtra86b74374e717 55629840384 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_2 : localRefute wiresExtra86b74374e717 869216256 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_3 : localRefute wiresExtra86b74374e717 323825683 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_4 : localRefute wiresExtra86b74374e717 20724920320 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_5 : localRefute wiresExtra86b74374e717 52626395185 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_6 : localRefute wiresExtra86b74374e717 55630049280 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_7 : localRefute wiresExtra86b74374e717 869216307 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_8 : localRefute wiresExtra86b74374e717 55629840435 7 1 := verifiedCut (by decide +kernel)
private theorem sub86b74374e717_9 : localRefute wiresExtra86b74374e717 323825664 6 1 := verifiedCut (by decide +kernel)
theorem validExtra86b74374e717 : ∀ p ∈ pricesExtra86b74374e717, localRefute wiresExtra86b74374e717 p.1 (p.2-1) 1 := ball_cons sub86b74374e717_0 (ball_cons sub86b74374e717_1 (ball_cons sub86b74374e717_2 (ball_cons sub86b74374e717_3 (ball_cons sub86b74374e717_4 (ball_cons sub86b74374e717_5 (ball_cons sub86b74374e717_6 (ball_cons sub86b74374e717_7 (ball_cons sub86b74374e717_8 (ball_cons sub86b74374e717_9 (ball_nil))))))))))
def wordsExtra86b74374e717 := inputWords wiresExtra86b74374e717 55630049331 1673855009 pricesExtra86b74374e717
def rootsExtra86b74374e717 := initialStates wordsExtra86b74374e717 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28a28a28a2 10
theorem settingsExtra86b74374e717 : checkInputs wiresExtra86b74374e717 55630049331 1673855009 53956194322 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28a28a28a28a2 10 pricesExtra86b74374e717 wordsExtra86b74374e717 = true := by decide +kernel
def child86b74374e717B := rootsExtra86b74374e717.flatMap (kidsLB 55630049331 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child86b74374e717U := rootsExtra86b74374e717.flatMap (kidsLU 55630049331 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
