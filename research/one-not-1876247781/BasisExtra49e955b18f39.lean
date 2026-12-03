import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra49e955b18f39 : List ℕ := [3712, 237568, 15204352, 34087042, 136348168, 272696336, 545392698]
def pricesExtra49e955b18f39 : List (ℕ × ℕ) := [(852172850, 8), (954207800, 8), (973319866, 9), (954433592, 8), (851971250, 8), (839068850, 8), (988286650, 9), (973082298, 8), (988520506, 9), (852176050, 9)]
private theorem sub49e955b18f39_0 : localRefute wiresExtra49e955b18f39 852172850 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_1 : localRefute wiresExtra49e955b18f39 954207800 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_2 : localRefute wiresExtra49e955b18f39 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_3 : localRefute wiresExtra49e955b18f39 954433592 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_4 : localRefute wiresExtra49e955b18f39 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_5 : localRefute wiresExtra49e955b18f39 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_6 : localRefute wiresExtra49e955b18f39 988286650 8 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_7 : localRefute wiresExtra49e955b18f39 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_8 : localRefute wiresExtra49e955b18f39 988520506 8 1 := verifiedCut (by decide +kernel)
private theorem sub49e955b18f39_9 : localRefute wiresExtra49e955b18f39 852176050 8 1 := verifiedCut (by decide +kernel)
theorem validExtra49e955b18f39 : ∀ p ∈ pricesExtra49e955b18f39, localRefute wiresExtra49e955b18f39 p.1 (p.2-1) 1 := ball_cons sub49e955b18f39_0 (ball_cons sub49e955b18f39_1 (ball_cons sub49e955b18f39_2 (ball_cons sub49e955b18f39_3 (ball_cons sub49e955b18f39_4 (ball_cons sub49e955b18f39_5 (ball_cons sub49e955b18f39_6 (ball_cons sub49e955b18f39_7 (ball_cons sub49e955b18f39_8 (ball_cons sub49e955b18f39_9 (ball_nil))))))))))
def wordsExtra49e955b18f39 := inputWords wiresExtra49e955b18f39 988524218 717292704 pricesExtra49e955b18f39
def rootsExtra49e955b18f39 := initialStates wordsExtra49e955b18f39 0x7ffffffffffffffffffffffff 0x820820820820820 0x8618a18a28a18a2 10
theorem settingsExtra49e955b18f39 : checkInputs wiresExtra49e955b18f39 988524218 717292704 271231514 0x7ffffffffffffffffffffffff 0x820820820820820 0x8618a18a28a18a2 10 pricesExtra49e955b18f39 wordsExtra49e955b18f39 = true := by decide +kernel
def child49e955b18f39B := rootsExtra49e955b18f39.flatMap (kidsLB 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child49e955b18f39U := rootsExtra49e955b18f39.flatMap (kidsLU 988524218 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
