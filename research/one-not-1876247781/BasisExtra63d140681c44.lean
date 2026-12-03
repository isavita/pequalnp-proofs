import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra63d140681c44 : List ℕ := [1920, 122880, 7864320, 34087042, 68174110, 136348168, 272696336]
def pricesExtra63d140681c44 : List (ℕ × ℕ) := [(469878556, 8), (369190294, 8), (511182750, 9), (477103900, 8), (374867350, 8), (503441310, 9), (503318430, 8), (477218588, 9), (511303710, 8), (436315776, 7)]
private theorem sub63d140681c44_0 : localRefute wiresExtra63d140681c44 469878556 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_1 : localRefute wiresExtra63d140681c44 369190294 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_2 : localRefute wiresExtra63d140681c44 511182750 8 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_3 : localRefute wiresExtra63d140681c44 477103900 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_4 : localRefute wiresExtra63d140681c44 374867350 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_5 : localRefute wiresExtra63d140681c44 503441310 8 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_6 : localRefute wiresExtra63d140681c44 503318430 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_7 : localRefute wiresExtra63d140681c44 477218588 8 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_8 : localRefute wiresExtra63d140681c44 511303710 7 1 := verifiedCut (by decide +kernel)
private theorem sub63d140681c44_9 : localRefute wiresExtra63d140681c44 436315776 6 1 := verifiedCut (by decide +kernel)
theorem validExtra63d140681c44 : ∀ p ∈ pricesExtra63d140681c44, localRefute wiresExtra63d140681c44 p.1 (p.2-1) 1 := ball_cons sub63d140681c44_0 (ball_cons sub63d140681c44_1 (ball_cons sub63d140681c44_2 (ball_cons sub63d140681c44_3 (ball_cons sub63d140681c44_4 (ball_cons sub63d140681c44_5 (ball_cons sub63d140681c44_6 (ball_cons sub63d140681c44_7 (ball_cons sub63d140681c44_8 (ball_cons sub63d140681c44_9 (ball_nil))))))))))
def wordsExtra63d140681c44 := inputWords wiresExtra63d140681c44 511305630 240206980 pricesExtra63d140681c44
def rootsExtra63d140681c44 := initialStates wordsExtra63d140681c44 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28628628a18a2 10
theorem settingsExtra63d140681c44 : checkInputs wiresExtra63d140681c44 511305630 240206980 271098650 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28628628a18a2 10 pricesExtra63d140681c44 wordsExtra63d140681c44 = true := by decide +kernel
def child63d140681c44B := rootsExtra63d140681c44.flatMap (kidsLB 511305630 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child63d140681c44U := rootsExtra63d140681c44.flatMap (kidsLU 511305630 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
