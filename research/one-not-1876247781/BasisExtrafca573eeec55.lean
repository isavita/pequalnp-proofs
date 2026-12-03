import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrafca573eeec55 : List ℕ := [2240, 143360, 1073745985, 2147491970, 37580963840]
def pricesExtrafca573eeec55 : List (ℕ × ℕ) := [(145635, 6), (36507224226, 5), (37580966115, 6), (2275, 5), (141474, 5), (2210, 4), (36507363490, 6), (35433615393, 4), (137313, 4), (37581107235, 5)]
private theorem subfca573eeec55_0 : localRefute wiresExtrafca573eeec55 145635 5 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_1 : localRefute wiresExtrafca573eeec55 36507224226 4 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_2 : localRefute wiresExtrafca573eeec55 37580966115 5 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_3 : localRefute wiresExtrafca573eeec55 2275 4 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_4 : localRefute wiresExtrafca573eeec55 141474 4 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_5 : localRefute wiresExtrafca573eeec55 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_6 : localRefute wiresExtrafca573eeec55 36507363490 5 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_7 : localRefute wiresExtrafca573eeec55 35433615393 3 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_8 : localRefute wiresExtrafca573eeec55 137313 3 1 := verifiedCut (by decide +kernel)
private theorem subfca573eeec55_9 : localRefute wiresExtrafca573eeec55 37581107235 4 1 := verifiedCut (by decide +kernel)
theorem validExtrafca573eeec55 : ∀ p ∈ pricesExtrafca573eeec55, localRefute wiresExtrafca573eeec55 p.1 (p.2-1) 1 := ball_cons subfca573eeec55_0 (ball_cons subfca573eeec55_1 (ball_cons subfca573eeec55_2 (ball_cons subfca573eeec55_3 (ball_cons subfca573eeec55_4 (ball_cons subfca573eeec55_5 (ball_cons subfca573eeec55_6 (ball_cons subfca573eeec55_7 (ball_cons subfca573eeec55_8 (ball_cons subfca573eeec55_9 (ball_nil))))))))))
def wordsExtrafca573eeec55 := inputWords wiresExtrafca573eeec55 37581109475 1073742049 pricesExtrafca573eeec55
def rootsExtrafca573eeec55 := initialStates wordsExtrafca573eeec55 0x7ffffffff 0x820820820820820 0x8a38e18e28a18a1 7
theorem settingsExtrafca573eeec55 : checkInputs wiresExtrafca573eeec55 37581109475 1073742049 36507367426 0x7ffffffff 0x820820820820820 0x8a38e18e28a18a1 7 pricesExtrafca573eeec55 wordsExtrafca573eeec55 = true := by decide +kernel
def childfca573eeec55B := rootsExtrafca573eeec55.flatMap (kidsLB 37581109475 0x7ffffffff 0x820820820820820 6)
def childfca573eeec55U := rootsExtrafca573eeec55.flatMap (kidsLU 37581109475 0x7ffffffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
