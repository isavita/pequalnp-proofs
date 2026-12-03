import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra20e0b09d1d5e : List ℕ := [50, 532610, 4260880, 4400144, 13107200]
def pricesExtra20e0b09d1d5e : List (ℕ × ℕ) := [(208050, 7), (13110450, 8), (9054336, 5), (2210, 4), (13315200, 6), (9054370, 6), (141474, 5), (8915106, 5), (8915072, 4), (12779568, 5)]
private theorem sub20e0b09d1d5e_0 : localRefute wiresExtra20e0b09d1d5e 208050 6 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_1 : localRefute wiresExtra20e0b09d1d5e 13110450 7 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_2 : localRefute wiresExtra20e0b09d1d5e 9054336 4 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_3 : localRefute wiresExtra20e0b09d1d5e 2210 3 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_4 : localRefute wiresExtra20e0b09d1d5e 13315200 5 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_5 : localRefute wiresExtra20e0b09d1d5e 9054370 5 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_6 : localRefute wiresExtra20e0b09d1d5e 141474 4 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_7 : localRefute wiresExtra20e0b09d1d5e 8915106 4 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_8 : localRefute wiresExtra20e0b09d1d5e 8915072 3 1 := verifiedCut (by decide +kernel)
private theorem sub20e0b09d1d5e_9 : localRefute wiresExtra20e0b09d1d5e 12779568 4 1 := verifiedCut (by decide +kernel)
theorem validExtra20e0b09d1d5e : ∀ p ∈ pricesExtra20e0b09d1d5e, localRefute wiresExtra20e0b09d1d5e p.1 (p.2-1) 1 := ball_cons sub20e0b09d1d5e_0 (ball_cons sub20e0b09d1d5e_1 (ball_cons sub20e0b09d1d5e_2 (ball_cons sub20e0b09d1d5e_3 (ball_cons sub20e0b09d1d5e_4 (ball_cons sub20e0b09d1d5e_5 (ball_cons sub20e0b09d1d5e_6 (ball_cons sub20e0b09d1d5e_7 (ball_cons sub20e0b09d1d5e_8 (ball_cons sub20e0b09d1d5e_9 (ball_nil))))))))))
def wordsExtra20e0b09d1d5e := inputWords wiresExtra20e0b09d1d5e 13315250 12649632 pricesExtra20e0b09d1d5e
def rootsExtra20e0b09d1d5e := initialStates wordsExtra20e0b09d1d5e 0xfffffffff 0x820820820820820 0x8e48e38a2923821 8
theorem settingsExtra20e0b09d1d5e : checkInputs wiresExtra20e0b09d1d5e 13315250 12649632 665618 0xfffffffff 0x820820820820820 0x8e48e38a2923821 8 pricesExtra20e0b09d1d5e wordsExtra20e0b09d1d5e = true := by decide +kernel
def child20e0b09d1d5eB := rootsExtra20e0b09d1d5e.flatMap (kidsLB 13315250 0xfffffffff 0x820820820820820 7)
def child20e0b09d1d5eU := rootsExtra20e0b09d1d5e.flatMap (kidsLU 13315250 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
