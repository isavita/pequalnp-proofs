import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac095d03e71ec : List ℕ := [1472, 34078848, 68157696, 272630784, 385875968]
def pricesExtrac095d03e71ec : List (ℕ × ℕ) := [(1835456, 5), (323747840, 5), (119275968, 6), (323749056, 6), (374867328, 6), (102236544, 5), (306709632, 5), (5768576, 5), (374865920, 5), (6030784, 5)]
private theorem subc095d03e71ec_0 : localRefute wiresExtrac095d03e71ec 1835456 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_1 : localRefute wiresExtrac095d03e71ec 323747840 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_2 : localRefute wiresExtrac095d03e71ec 119275968 5 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_3 : localRefute wiresExtrac095d03e71ec 323749056 5 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_4 : localRefute wiresExtrac095d03e71ec 374867328 5 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_5 : localRefute wiresExtrac095d03e71ec 102236544 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_6 : localRefute wiresExtrac095d03e71ec 306709632 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_7 : localRefute wiresExtrac095d03e71ec 5768576 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_8 : localRefute wiresExtrac095d03e71ec 374865920 4 1 := verifiedCut (by decide +kernel)
private theorem subc095d03e71ec_9 : localRefute wiresExtrac095d03e71ec 6030784 4 1 := verifiedCut (by decide +kernel)
theorem validExtrac095d03e71ec : ∀ p ∈ pricesExtrac095d03e71ec, localRefute wiresExtrac095d03e71ec p.1 (p.2-1) 1 := ball_cons subc095d03e71ec_0 (ball_cons subc095d03e71ec_1 (ball_cons subc095d03e71ec_2 (ball_cons subc095d03e71ec_3 (ball_cons subc095d03e71ec_4 (ball_cons subc095d03e71ec_5 (ball_cons subc095d03e71ec_6 (ball_cons subc095d03e71ec_7 (ball_cons subc095d03e71ec_8 (ball_cons subc095d03e71ec_9 (ball_nil))))))))))
def wordsExtrac095d03e71ec := inputWords wiresExtrac095d03e71ec 391906752 122946752 pricesExtrac095d03e71ec
def rootsExtrac095d03e71ec := initialStates wordsExtrac095d03e71ec 0x7ffffff 0x820820820820820 0x8a28a28a18618a2 7
theorem settingsExtrac095d03e71ec : checkInputs wiresExtrac095d03e71ec 391906752 122946752 268960000 0x7ffffff 0x820820820820820 0x8a28a28a18618a2 7 pricesExtrac095d03e71ec wordsExtrac095d03e71ec = true := by decide +kernel
def childc095d03e71ecB := rootsExtrac095d03e71ec.flatMap (kidsLB 391906752 0x7ffffff 0x820820820820820 6)
def childc095d03e71ecU := rootsExtrac095d03e71ec.flatMap (kidsLU 391906752 0x7ffffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
