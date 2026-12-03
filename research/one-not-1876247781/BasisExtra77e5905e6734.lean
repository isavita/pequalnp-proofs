import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra77e5905e6734 : List ℕ := [30, 1920, 122880, 7864320, 34087042, 136348168, 272696336, 340870420]
def pricesExtra77e5905e6734 : List (ℕ × ℕ) := [(340870400, 6), (369100182, 7), (469878556, 8), (511182720, 8), (477103900, 8), (503441280, 8), (374957462, 9), (335545600, 4), (477218560, 8), (369190272, 7)]
private theorem sub77e5905e6734_0 : localRefute wiresExtra77e5905e6734 340870400 5 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_1 : localRefute wiresExtra77e5905e6734 369100182 6 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_2 : localRefute wiresExtra77e5905e6734 469878556 7 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_3 : localRefute wiresExtra77e5905e6734 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_4 : localRefute wiresExtra77e5905e6734 477103900 7 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_5 : localRefute wiresExtra77e5905e6734 503441280 7 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_6 : localRefute wiresExtra77e5905e6734 374957462 8 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_7 : localRefute wiresExtra77e5905e6734 335545600 3 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_8 : localRefute wiresExtra77e5905e6734 477218560 7 1 := verifiedCut (by decide +kernel)
private theorem sub77e5905e6734_9 : localRefute wiresExtra77e5905e6734 369190272 6 1 := verifiedCut (by decide +kernel)
theorem validExtra77e5905e6734 : ∀ p ∈ pricesExtra77e5905e6734, localRefute wiresExtra77e5905e6734 p.1 (p.2-1) 1 := ball_cons sub77e5905e6734_0 (ball_cons sub77e5905e6734_1 (ball_cons sub77e5905e6734_2 (ball_cons sub77e5905e6734_3 (ball_cons sub77e5905e6734_4 (ball_cons sub77e5905e6734_5 (ball_cons sub77e5905e6734_6 (ball_cons sub77e5905e6734_7 (ball_cons sub77e5905e6734_8 (ball_cons sub77e5905e6734_9 (ball_nil))))))))))
def wordsExtra77e5905e6734 := inputWords wiresExtra77e5905e6734 511305630 240206980 pricesExtra77e5905e6734
def rootsExtra77e5905e6734 := initialStates wordsExtra77e5905e6734 0xfffffffffffffffffffffffff 0x820820820820820 0x8e29a18a28a28e4 10
theorem settingsExtra77e5905e6734 : checkInputs wiresExtra77e5905e6734 511305630 240206980 271098650 0xfffffffffffffffffffffffff 0x820820820820820 0x8e29a18a28a28e4 10 pricesExtra77e5905e6734 wordsExtra77e5905e6734 = true := by decide +kernel
def child77e5905e6734B := rootsExtra77e5905e6734.flatMap (kidsLB 511305630 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child77e5905e6734U := rootsExtra77e5905e6734.flatMap (kidsLU 511305630 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
