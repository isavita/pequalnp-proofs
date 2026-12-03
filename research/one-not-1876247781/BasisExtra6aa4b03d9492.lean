import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra6aa4b03d9492 : List ℕ := [1984, 126976, 8126464, 17043520, 34087040, 68174080, 272696320, 409044480]
def pricesExtra6aa4b03d9492 : List (ℕ × ℕ) := [(402753024, 5), (511182720, 8), (408944640, 4), (486659904, 8), (503441280, 8), (494262080, 9), (408946176, 5), (409042944, 5), (402654720, 4), (402751488, 4)]
private theorem sub6aa4b03d9492_0 : localRefute wiresExtra6aa4b03d9492 402753024 4 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_1 : localRefute wiresExtra6aa4b03d9492 511182720 7 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_2 : localRefute wiresExtra6aa4b03d9492 408944640 3 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_3 : localRefute wiresExtra6aa4b03d9492 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_4 : localRefute wiresExtra6aa4b03d9492 503441280 7 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_5 : localRefute wiresExtra6aa4b03d9492 494262080 8 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_6 : localRefute wiresExtra6aa4b03d9492 408946176 4 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_7 : localRefute wiresExtra6aa4b03d9492 409042944 4 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_8 : localRefute wiresExtra6aa4b03d9492 402654720 3 1 := verifiedCut (by decide +kernel)
private theorem sub6aa4b03d9492_9 : localRefute wiresExtra6aa4b03d9492 402751488 3 1 := verifiedCut (by decide +kernel)
theorem validExtra6aa4b03d9492 : ∀ p ∈ pricesExtra6aa4b03d9492, localRefute wiresExtra6aa4b03d9492 p.1 (p.2-1) 1 := ball_cons sub6aa4b03d9492_0 (ball_cons sub6aa4b03d9492_1 (ball_cons sub6aa4b03d9492_2 (ball_cons sub6aa4b03d9492_3 (ball_cons sub6aa4b03d9492_4 (ball_cons sub6aa4b03d9492_5 (ball_cons sub6aa4b03d9492_6 (ball_cons sub6aa4b03d9492_7 (ball_cons sub6aa4b03d9492_8 (ball_cons sub6aa4b03d9492_9 (ball_nil))))))))))
def wordsExtra6aa4b03d9492 := inputWords wiresExtra6aa4b03d9492 528349120 257246400 pricesExtra6aa4b03d9492
def rootsExtra6aa4b03d9492 := initialStates wordsExtra6aa4b03d9492 0xffffffffffffffffffffffff 0x820820820820820 0x9a69658628a68a5 10
theorem settingsExtra6aa4b03d9492 : checkInputs wiresExtra6aa4b03d9492 528349120 257246400 271102720 0xffffffffffffffffffffffff 0x820820820820820 0x9a69658628a68a5 10 pricesExtra6aa4b03d9492 wordsExtra6aa4b03d9492 = true := by decide +kernel
def child6aa4b03d9492B := rootsExtra6aa4b03d9492.flatMap (kidsLB 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
def child6aa4b03d9492U := rootsExtra6aa4b03d9492.flatMap (kidsLU 528349120 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
