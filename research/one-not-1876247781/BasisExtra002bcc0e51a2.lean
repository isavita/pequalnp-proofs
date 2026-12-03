import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra002bcc0e51a2 : List ℕ := [29, 118784, 4362092548, 9076506632, 17448370192, 31138512896]
def pricesExtra002bcc0e51a2 : List (ℕ × ℕ) := [(31625170944, 8), (14176800781, 8), (419532825, 6), (22548664341, 7), (14176800768, 6), (27263078400, 6), (486658077, 7), (27263078425, 7), (22900985856, 7), (31138631709, 8)]
private theorem sub002bcc0e51a2_0 : localRefute wiresExtra002bcc0e51a2 31625170944 7 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_1 : localRefute wiresExtra002bcc0e51a2 14176800781 7 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_2 : localRefute wiresExtra002bcc0e51a2 419532825 5 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_3 : localRefute wiresExtra002bcc0e51a2 22548664341 6 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_4 : localRefute wiresExtra002bcc0e51a2 14176800768 5 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_5 : localRefute wiresExtra002bcc0e51a2 27263078400 5 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_6 : localRefute wiresExtra002bcc0e51a2 486658077 6 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_7 : localRefute wiresExtra002bcc0e51a2 27263078425 6 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_8 : localRefute wiresExtra002bcc0e51a2 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem sub002bcc0e51a2_9 : localRefute wiresExtra002bcc0e51a2 31138631709 7 1 := verifiedCut (by decide +kernel)
theorem validExtra002bcc0e51a2 : ∀ p ∈ pricesExtra002bcc0e51a2, localRefute wiresExtra002bcc0e51a2 p.1 (p.2-1) 1 := ball_cons sub002bcc0e51a2_0 (ball_cons sub002bcc0e51a2_1 (ball_cons sub002bcc0e51a2_2 (ball_cons sub002bcc0e51a2_3 (ball_cons sub002bcc0e51a2_4 (ball_cons sub002bcc0e51a2_5 (ball_cons sub002bcc0e51a2_6 (ball_cons sub002bcc0e51a2_7 (ball_cons sub002bcc0e51a2_8 (ball_cons sub002bcc0e51a2_9 (ball_nil))))))))))
def wordsExtra002bcc0e51a2 := inputWords wiresExtra002bcc0e51a2 31625170973 1291927557 pricesExtra002bcc0e51a2
def rootsExtra002bcc0e51a2 := initialStates wordsExtra002bcc0e51a2 0xffffffffffffffff 0x820820820820820 0x8628a28e38a3861 9
theorem settingsExtra002bcc0e51a2 : checkInputs wiresExtra002bcc0e51a2 31625170973 1291927557 30333243416 0xffffffffffffffff 0x820820820820820 0x8628a28e38a3861 9 pricesExtra002bcc0e51a2 wordsExtra002bcc0e51a2 = true := by decide +kernel
def child002bcc0e51a2B := rootsExtra002bcc0e51a2.flatMap (kidsLB 31625170973 0xffffffffffffffff 0x820820820820820 8)
def child002bcc0e51a2U := rootsExtra002bcc0e51a2.flatMap (kidsLU 31625170973 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
