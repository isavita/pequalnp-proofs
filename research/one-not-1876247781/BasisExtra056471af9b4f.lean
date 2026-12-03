import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra056471af9b4f : List ℕ := [23, 1472, 34087042, 68174084, 272696336, 272725008, 385875968]
def pricesExtra056471af9b4f : List (ℕ × ℕ) := [(4526097, 7), (289738752, 7), (1864128, 7), (392000960, 9), (323825683, 8), (5592405, 8), (323825664, 7), (6124992, 8), (357913920, 8), (119304640, 8)]
private theorem sub056471af9b4f_0 : localRefute wiresExtra056471af9b4f 4526097 6 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_1 : localRefute wiresExtra056471af9b4f 289738752 6 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_2 : localRefute wiresExtra056471af9b4f 1864128 6 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_3 : localRefute wiresExtra056471af9b4f 392000960 8 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_4 : localRefute wiresExtra056471af9b4f 323825683 7 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_5 : localRefute wiresExtra056471af9b4f 5592405 7 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_6 : localRefute wiresExtra056471af9b4f 323825664 6 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_7 : localRefute wiresExtra056471af9b4f 6124992 7 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_8 : localRefute wiresExtra056471af9b4f 357913920 7 1 := verifiedCut (by decide +kernel)
private theorem sub056471af9b4f_9 : localRefute wiresExtra056471af9b4f 119304640 7 1 := verifiedCut (by decide +kernel)
theorem validExtra056471af9b4f : ∀ p ∈ pricesExtra056471af9b4f, localRefute wiresExtra056471af9b4f p.1 (p.2-1) 1 := ball_cons sub056471af9b4f_0 (ball_cons sub056471af9b4f_1 (ball_cons sub056471af9b4f_2 (ball_cons sub056471af9b4f_3 (ball_cons sub056471af9b4f_4 (ball_cons sub056471af9b4f_5 (ball_cons sub056471af9b4f_6 (ball_cons sub056471af9b4f_7 (ball_cons sub056471af9b4f_8 (ball_cons sub056471af9b4f_9 (ball_nil))))))))))
def wordsExtra056471af9b4f := inputWords wiresExtra056471af9b4f 392000983 123028677 pricesExtra056471af9b4f
def rootsExtra056471af9b4f := initialStates wordsExtra056471af9b4f 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a38a28638e3 10
theorem settingsExtra056471af9b4f : checkInputs wiresExtra056471af9b4f 392000983 123028677 268972306 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28a38a28638e3 10 pricesExtra056471af9b4f wordsExtra056471af9b4f = true := by decide +kernel
def child056471af9b4fB := rootsExtra056471af9b4f.flatMap (kidsLB 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
def child056471af9b4fU := rootsExtra056471af9b4f.flatMap (kidsLU 392000983 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
