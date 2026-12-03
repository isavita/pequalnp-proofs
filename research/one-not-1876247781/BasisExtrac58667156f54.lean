import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac58667156f54 : List ℕ := [3392, 4161, 16644, 66576, 217088]
def pricesExtrac58667156f54 : List (ℕ × ℕ) := [(203889, 7), (216372, 7), (153957, 6), (3120, 4), (196656, 4), (3185, 5), (213044, 5), (199728, 5), (87381, 6), (1300, 4)]
private theorem subc58667156f54_0 : localRefute wiresExtrac58667156f54 203889 6 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_1 : localRefute wiresExtrac58667156f54 216372 6 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_2 : localRefute wiresExtrac58667156f54 153957 5 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_3 : localRefute wiresExtrac58667156f54 3120 3 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_4 : localRefute wiresExtrac58667156f54 196656 3 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_5 : localRefute wiresExtrac58667156f54 3185 4 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_6 : localRefute wiresExtrac58667156f54 213044 4 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_7 : localRefute wiresExtrac58667156f54 199728 4 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_8 : localRefute wiresExtrac58667156f54 87381 5 1 := verifiedCut (by decide +kernel)
private theorem subc58667156f54_9 : localRefute wiresExtrac58667156f54 1300 3 1 := verifiedCut (by decide +kernel)
theorem validExtrac58667156f54 : ∀ p ∈ pricesExtrac58667156f54, localRefute wiresExtrac58667156f54 p.1 (p.2-1) 1 := ball_cons subc58667156f54_0 (ball_cons subc58667156f54_1 (ball_cons subc58667156f54_2 (ball_cons subc58667156f54_3 (ball_cons subc58667156f54_4 (ball_cons subc58667156f54_5 (ball_cons subc58667156f54_6 (ball_cons subc58667156f54_7 (ball_cons subc58667156f54_8 (ball_cons subc58667156f54_9 (ball_nil))))))))))
def wordsExtrac58667156f54 := inputWords wiresExtrac58667156f54 220533 83045 pricesExtrac58667156f54
def rootsExtrac58667156f54 := initialStates wordsExtrac58667156f54 0x7ffffffff 0x820820820820820 0x9228e38e4922861 8
theorem settingsExtrac58667156f54 : checkInputs wiresExtrac58667156f54 220533 83045 137488 0x7ffffffff 0x820820820820820 0x9228e38e4922861 8 pricesExtrac58667156f54 wordsExtrac58667156f54 = true := by decide +kernel
def childc58667156f54B := rootsExtrac58667156f54.flatMap (kidsLB 220533 0x7ffffffff 0x820820820820820 7)
def childc58667156f54U := rootsExtrac58667156f54.flatMap (kidsLU 220533 0x7ffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
