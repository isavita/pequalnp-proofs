import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra11d047cc8ae2 : List ℕ := [3712, 15208064, 34078850, 136315400, 272630800, 973078528]
def pricesExtra11d047cc8ae2 : List (ℕ × ℕ) := [(13110450, 7), (851971250, 8), (15208122, 8), (954204216, 6), (11012736, 5), (973082298, 8), (988286592, 8), (13110400, 5), (851968050, 6), (954207800, 7)]
private theorem sub11d047cc8ae2_0 : localRefute wiresExtra11d047cc8ae2 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_1 : localRefute wiresExtra11d047cc8ae2 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_2 : localRefute wiresExtra11d047cc8ae2 15208122 7 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_3 : localRefute wiresExtra11d047cc8ae2 954204216 5 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_4 : localRefute wiresExtra11d047cc8ae2 11012736 4 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_5 : localRefute wiresExtra11d047cc8ae2 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_6 : localRefute wiresExtra11d047cc8ae2 988286592 7 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_7 : localRefute wiresExtra11d047cc8ae2 13110400 4 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_8 : localRefute wiresExtra11d047cc8ae2 851968050 5 1 := verifiedCut (by decide +kernel)
private theorem sub11d047cc8ae2_9 : localRefute wiresExtra11d047cc8ae2 954207800 6 1 := verifiedCut (by decide +kernel)
theorem validExtra11d047cc8ae2 : ∀ p ∈ pricesExtra11d047cc8ae2, localRefute wiresExtra11d047cc8ae2 p.1 (p.2-1) 1 := ball_cons sub11d047cc8ae2_0 (ball_cons sub11d047cc8ae2_1 (ball_cons sub11d047cc8ae2_2 (ball_cons sub11d047cc8ae2_3 (ball_cons sub11d047cc8ae2_4 (ball_cons sub11d047cc8ae2_5 (ball_cons sub11d047cc8ae2_6 (ball_cons sub11d047cc8ae2_7 (ball_cons sub11d047cc8ae2_8 (ball_cons sub11d047cc8ae2_9 (ball_nil))))))))))
def wordsExtra11d047cc8ae2 := inputWords wiresExtra11d047cc8ae2 988286650 717227168 pricesExtra11d047cc8ae2
def rootsExtra11d047cc8ae2 := initialStates wordsExtra11d047cc8ae2 0xffffffffffffffff 0x820820820820820 0x8a39218648e1862 9
theorem settingsExtra11d047cc8ae2 : checkInputs wiresExtra11d047cc8ae2 988286650 717227168 271059482 0xffffffffffffffff 0x820820820820820 0x8a39218648e1862 9 pricesExtra11d047cc8ae2 wordsExtra11d047cc8ae2 = true := by decide +kernel
def child11d047cc8ae2B := rootsExtra11d047cc8ae2.flatMap (kidsLB 988286650 0xffffffffffffffff 0x820820820820820 8)
def child11d047cc8ae2U := rootsExtra11d047cc8ae2.flatMap (kidsLU 988286650 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
