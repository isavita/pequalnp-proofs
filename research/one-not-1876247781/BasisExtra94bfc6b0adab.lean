import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra94bfc6b0adab : List ℕ := [29, 118784, 486539264, 1090523201, 4362092804, 8724185608, 17448371216, 31138512896]
def pricesExtra94bfc6b0adab : List (ℕ × ℕ) := [(469763868, 7), (469878556, 8), (30534534940, 8), (486541149, 8), (27263080000, 7), (21474919700, 6), (20805, 5), (22900987200, 7), (31138633565, 8), (419534425, 7)]
private theorem sub94bfc6b0adab_0 : localRefute wiresExtra94bfc6b0adab 469763868 6 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_1 : localRefute wiresExtra94bfc6b0adab 469878556 7 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_2 : localRefute wiresExtra94bfc6b0adab 30534534940 7 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_3 : localRefute wiresExtra94bfc6b0adab 486541149 7 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_4 : localRefute wiresExtra94bfc6b0adab 27263080000 6 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_5 : localRefute wiresExtra94bfc6b0adab 21474919700 5 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_6 : localRefute wiresExtra94bfc6b0adab 20805 4 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_7 : localRefute wiresExtra94bfc6b0adab 22900987200 6 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_8 : localRefute wiresExtra94bfc6b0adab 31138633565 7 1 := verifiedCut (by decide +kernel)
private theorem sub94bfc6b0adab_9 : localRefute wiresExtra94bfc6b0adab 419534425 6 1 := verifiedCut (by decide +kernel)
theorem validExtra94bfc6b0adab : ∀ p ∈ pricesExtra94bfc6b0adab, localRefute wiresExtra94bfc6b0adab p.1 (p.2-1) 1 := ball_cons sub94bfc6b0adab_0 (ball_cons sub94bfc6b0adab_1 (ball_cons sub94bfc6b0adab_2 (ball_cons sub94bfc6b0adab_3 (ball_cons sub94bfc6b0adab_4 (ball_cons sub94bfc6b0adab_5 (ball_cons sub94bfc6b0adab_6 (ball_cons sub94bfc6b0adab_7 (ball_cons sub94bfc6b0adab_8 (ball_cons sub94bfc6b0adab_9 (ball_nil))))))))))
def wordsExtra94bfc6b0adab := inputWords wiresExtra94bfc6b0adab 31625172829 1291928645 pricesExtra94bfc6b0adab
def rootsExtra94bfc6b0adab := initialStates wordsExtra94bfc6b0adab 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28e59238a28a3 10
theorem settingsExtra94bfc6b0adab : checkInputs wiresExtra94bfc6b0adab 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8e28e59238a28a3 10 pricesExtra94bfc6b0adab wordsExtra94bfc6b0adab = true := by decide +kernel
def child94bfc6b0adabB := rootsExtra94bfc6b0adab.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child94bfc6b0adabU := rootsExtra94bfc6b0adab.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
