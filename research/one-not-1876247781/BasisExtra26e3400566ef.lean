import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra26e3400566ef : List ℕ := [86016, 1090523136, 17448370176, 17532256256]
def pricesExtra26e3400566ef : List (ℕ × ℕ) := [(5452615680, 5), (5368729600, 4), (352407552, 5), (21810380800, 2), (18538893312, 4), (21810462720, 3), (22900899840, 3), (22548664320, 4), (18253680640, 4), (83906560, 2)]
private theorem sub26e3400566ef_0 : localRefute wiresExtra26e3400566ef 5452615680 4 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_1 : localRefute wiresExtra26e3400566ef 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_2 : localRefute wiresExtra26e3400566ef 352407552 4 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_3 : localRefute wiresExtra26e3400566ef 21810380800 1 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_4 : localRefute wiresExtra26e3400566ef 18538893312 3 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_5 : localRefute wiresExtra26e3400566ef 21810462720 2 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_6 : localRefute wiresExtra26e3400566ef 22900899840 2 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_7 : localRefute wiresExtra26e3400566ef 22548664320 3 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_8 : localRefute wiresExtra26e3400566ef 18253680640 3 1 := verifiedCut (by decide +kernel)
private theorem sub26e3400566ef_9 : localRefute wiresExtra26e3400566ef 83906560 1 1 := verifiedCut (by decide +kernel)
theorem validExtra26e3400566ef : ∀ p ∈ pricesExtra26e3400566ef, localRefute wiresExtra26e3400566ef p.1 (p.2-1) 1 := ball_cons sub26e3400566ef_0 (ball_cons sub26e3400566ef_1 (ball_cons sub26e3400566ef_2 (ball_cons sub26e3400566ef_3 (ball_cons sub26e3400566ef_4 (ball_cons sub26e3400566ef_5 (ball_cons sub26e3400566ef_6 (ball_cons sub26e3400566ef_7 (ball_cons sub26e3400566ef_8 (ball_cons sub26e3400566ef_9 (ball_nil))))))))))
def wordsExtra26e3400566ef := inputWords wiresExtra26e3400566ef 22900985856 1157709824 pricesExtra26e3400566ef
def rootsExtra26e3400566ef := initialStates wordsExtra26e3400566ef 0xfffff 0x820820820820820 0x9638e49239628e2 7
theorem settingsExtra26e3400566ef : checkInputs wiresExtra26e3400566ef 22900985856 1157709824 21743276032 0xfffff 0x820820820820820 0x9638e49239628e2 7 pricesExtra26e3400566ef wordsExtra26e3400566ef = true := by decide +kernel
def child26e3400566efB := rootsExtra26e3400566ef.flatMap (kidsLB 22900985856 0xfffff 0x820820820820820 6)
def child26e3400566efU := rootsExtra26e3400566ef.flatMap (kidsLU 22900985856 0xfffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
