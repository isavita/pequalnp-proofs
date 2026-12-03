import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2ab10a46f00e : List ℕ := [86016, 1073745921, 17179934736, 17179934741]
def pricesExtra2ab10a46f00e : List (ℕ × ℕ) := [(5368729605, 5), (5368729600, 4), (86037, 5), (21474836500, 2), (18253680657, 4), (21474918420, 3), (22548578325, 3), (22548664320, 4), (18253680640, 4), (20485, 2)]
private theorem sub2ab10a46f00e_0 : localRefute wiresExtra2ab10a46f00e 5368729605 4 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_1 : localRefute wiresExtra2ab10a46f00e 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_2 : localRefute wiresExtra2ab10a46f00e 86037 4 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_3 : localRefute wiresExtra2ab10a46f00e 21474836500 1 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_4 : localRefute wiresExtra2ab10a46f00e 18253680657 3 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_5 : localRefute wiresExtra2ab10a46f00e 21474918420 2 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_6 : localRefute wiresExtra2ab10a46f00e 22548578325 2 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_7 : localRefute wiresExtra2ab10a46f00e 22548664320 3 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_8 : localRefute wiresExtra2ab10a46f00e 18253680640 3 1 := verifiedCut (by decide +kernel)
private theorem sub2ab10a46f00e_9 : localRefute wiresExtra2ab10a46f00e 20485 1 1 := verifiedCut (by decide +kernel)
theorem validExtra2ab10a46f00e : ∀ p ∈ pricesExtra2ab10a46f00e, localRefute wiresExtra2ab10a46f00e p.1 (p.2-1) 1 := ball_cons sub2ab10a46f00e_0 (ball_cons sub2ab10a46f00e_1 (ball_cons sub2ab10a46f00e_2 (ball_cons sub2ab10a46f00e_3 (ball_cons sub2ab10a46f00e_4 (ball_cons sub2ab10a46f00e_5 (ball_cons sub2ab10a46f00e_6 (ball_cons sub2ab10a46f00e_7 (ball_cons sub2ab10a46f00e_8 (ball_cons sub2ab10a46f00e_9 (ball_nil))))))))))
def wordsExtra2ab10a46f00e := inputWords wiresExtra2ab10a46f00e 22548664341 1073823749 pricesExtra2ab10a46f00e
def rootsExtra2ab10a46f00e := initialStates wordsExtra2ab10a46f00e 0xfffff 0x820820820820820 0x9638e49239628e2 7
theorem settingsExtra2ab10a46f00e : checkInputs wiresExtra2ab10a46f00e 22548664341 1073823749 21474840592 0xfffff 0x820820820820820 0x9638e49239628e2 7 pricesExtra2ab10a46f00e wordsExtra2ab10a46f00e = true := by decide +kernel
def child2ab10a46f00eB := rootsExtra2ab10a46f00e.flatMap (kidsLB 22548664341 0xfffff 0x820820820820820 6)
def child2ab10a46f00eU := rootsExtra2ab10a46f00e.flatMap (kidsLU 22548664341 0xfffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
