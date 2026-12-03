import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7a4ede4acbf9 : List ℕ := [14680064, 272630784, 408946176, 939524096]
def pricesExtra7a4ede4acbf9 : List (ℕ × ℕ) := [(402654720, 4), (817892352, 5), (954204160, 5), (408946176, 4), (939527680, 4), (805309440, 4), (408944640, 4), (10488320, 2), (14683648, 3), (681576960, 3)]
private theorem sub7a4ede4acbf9_0 : localRefute wiresExtra7a4ede4acbf9 402654720 3 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_1 : localRefute wiresExtra7a4ede4acbf9 817892352 4 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_2 : localRefute wiresExtra7a4ede4acbf9 954204160 4 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_3 : localRefute wiresExtra7a4ede4acbf9 408946176 3 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_4 : localRefute wiresExtra7a4ede4acbf9 939527680 3 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_5 : localRefute wiresExtra7a4ede4acbf9 805309440 3 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_6 : localRefute wiresExtra7a4ede4acbf9 408944640 3 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_7 : localRefute wiresExtra7a4ede4acbf9 10488320 1 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_8 : localRefute wiresExtra7a4ede4acbf9 14683648 2 1 := verifiedCut (by decide +kernel)
private theorem sub7a4ede4acbf9_9 : localRefute wiresExtra7a4ede4acbf9 681576960 2 1 := verifiedCut (by decide +kernel)
theorem validExtra7a4ede4acbf9 : ∀ p ∈ pricesExtra7a4ede4acbf9, localRefute wiresExtra7a4ede4acbf9 p.1 (p.2-1) 1 := ball_cons sub7a4ede4acbf9_0 (ball_cons sub7a4ede4acbf9_1 (ball_cons sub7a4ede4acbf9_2 (ball_cons sub7a4ede4acbf9_3 (ball_cons sub7a4ede4acbf9_4 (ball_cons sub7a4ede4acbf9_5 (ball_cons sub7a4ede4acbf9_6 (ball_cons sub7a4ede4acbf9_7 (ball_cons sub7a4ede4acbf9_8 (ball_cons sub7a4ede4acbf9_9 (ball_nil))))))))))
def wordsExtra7a4ede4acbf9 := inputWords wiresExtra7a4ede4acbf9 954207744 683672576 pricesExtra7a4ede4acbf9
def rootsExtra7a4ede4acbf9 := initialStates wordsExtra7a4ede4acbf9 0xfffff 0x820820820820820 0x9249638e38e28a3 7
theorem settingsExtra7a4ede4acbf9 : checkInputs wiresExtra7a4ede4acbf9 954207744 683672576 270535168 0xfffff 0x820820820820820 0x9249638e38e28a3 7 pricesExtra7a4ede4acbf9 wordsExtra7a4ede4acbf9 = true := by decide +kernel
def child7a4ede4acbf9B := rootsExtra7a4ede4acbf9.flatMap (kidsLB 954207744 0xfffff 0x820820820820820 6)
def child7a4ede4acbf9U := rootsExtra7a4ede4acbf9.flatMap (kidsLU 954207744 0xfffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
