import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra270a7076102b : List ℕ := [23, 1472, 94208, 2148016258, 4296032516, 17184130064, 17185965072, 24696061952]
def pricesExtra270a7076102b : List (ℕ × ℕ) := [(7516221440, 5), (29127, 6), (1331520, 5), (22554169365, 7), (7518028224, 6), (24702186944, 8), (22548665664, 7), (6125015, 8), (24702092759, 8), (7516193223, 6)]
private theorem sub270a7076102b_0 : localRefute wiresExtra270a7076102b 7516221440 4 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_1 : localRefute wiresExtra270a7076102b 29127 5 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_2 : localRefute wiresExtra270a7076102b 1331520 4 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_3 : localRefute wiresExtra270a7076102b 22554169365 6 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_4 : localRefute wiresExtra270a7076102b 7518028224 5 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_5 : localRefute wiresExtra270a7076102b 24702186944 7 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_6 : localRefute wiresExtra270a7076102b 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_7 : localRefute wiresExtra270a7076102b 6125015 7 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_8 : localRefute wiresExtra270a7076102b 24702092759 7 1 := verifiedCut (by decide +kernel)
private theorem sub270a7076102b_9 : localRefute wiresExtra270a7076102b 7516193223 5 1 := verifiedCut (by decide +kernel)
theorem validExtra270a7076102b : ∀ p ∈ pricesExtra270a7076102b, localRefute wiresExtra270a7076102b p.1 (p.2-1) 1 := ball_cons sub270a7076102b_0 (ball_cons sub270a7076102b_1 (ball_cons sub270a7076102b_2 (ball_cons sub270a7076102b_3 (ball_cons sub270a7076102b_4 (ball_cons sub270a7076102b_5 (ball_cons sub270a7076102b_6 (ball_cons sub270a7076102b_7 (ball_cons sub270a7076102b_8 (ball_cons sub270a7076102b_9 (ball_nil))))))))))
def wordsExtra270a7076102b := inputWords wiresExtra270a7076102b 24702186967 1079329989 pricesExtra270a7076102b
def rootsExtra270a7076102b := initialStates wordsExtra270a7076102b 0x7ffffffffffffffffffffffff 0x820820820820820 0x9228a38a48e5925 10
theorem settingsExtra270a7076102b : checkInputs wiresExtra270a7076102b 24702186967 1079329989 23622856978 0x7ffffffffffffffffffffffff 0x820820820820820 0x9228a38a48e5925 10 pricesExtra270a7076102b wordsExtra270a7076102b = true := by decide +kernel
def child270a7076102bB := rootsExtra270a7076102b.flatMap (kidsLB 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def child270a7076102bU := rootsExtra270a7076102b.flatMap (kidsLU 24702186967 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
