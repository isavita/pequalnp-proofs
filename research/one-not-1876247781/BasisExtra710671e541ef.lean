import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra710671e541ef : List ℕ := [47, 3008, 1073745985, 4294983940, 34359871520, 50465899016]
def pricesExtra710671e541ef : List (ℕ × ℕ) := [(16106189760, 7), (158118, 7), (49392315310, 8), (46171077355, 8), (41876093415, 9), (195567, 9), (16106189775, 8), (7516221895, 8), (41876093376, 8), (7516221888, 7)]
private theorem sub710671e541ef_0 : localRefute wiresExtra710671e541ef 16106189760 6 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_1 : localRefute wiresExtra710671e541ef 158118 6 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_2 : localRefute wiresExtra710671e541ef 49392315310 7 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_3 : localRefute wiresExtra710671e541ef 46171077355 7 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_4 : localRefute wiresExtra710671e541ef 41876093415 8 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_5 : localRefute wiresExtra710671e541ef 195567 8 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_6 : localRefute wiresExtra710671e541ef 16106189775 7 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_7 : localRefute wiresExtra710671e541ef 7516221895 7 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_8 : localRefute wiresExtra710671e541ef 41876093376 7 1 := verifiedCut (by decide +kernel)
private theorem sub710671e541ef_9 : localRefute wiresExtra710671e541ef 7516221888 6 1 := verifiedCut (by decide +kernel)
theorem validExtra710671e541ef : ∀ p ∈ pricesExtra710671e541ef, localRefute wiresExtra710671e541ef p.1 (p.2-1) 1 := ball_cons sub710671e541ef_0 (ball_cons sub710671e541ef_1 (ball_cons sub710671e541ef_2 (ball_cons sub710671e541ef_3 (ball_cons sub710671e541ef_4 (ball_cons sub710671e541ef_5 (ball_cons sub710671e541ef_6 (ball_cons sub710671e541ef_7 (ball_cons sub710671e541ef_8 (ball_cons sub710671e541ef_9 (ball_nil))))))))))
def wordsExtra710671e541ef := inputWords wiresExtra710671e541ef 50466061295 1073758437 pricesExtra710671e541ef
def rootsExtra710671e541ef := initialStates wordsExtra710671e541ef 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a28618a28e3 10
theorem settingsExtra710671e541ef : checkInputs wiresExtra710671e541ef 50466061295 1073758437 49392302858 0x7ffffffffffffffffffffff 0x820820820820820 0x8e28a28618a28e3 10 pricesExtra710671e541ef wordsExtra710671e541ef = true := by decide +kernel
def child710671e541efB := rootsExtra710671e541ef.flatMap (kidsLB 50466061295 0x7ffffffffffffffffffffff 0x820820820820820 9)
def child710671e541efU := rootsExtra710671e541ef.flatMap (kidsLU 50466061295 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
