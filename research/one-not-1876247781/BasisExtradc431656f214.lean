import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtradc431656f214 : List ℕ := [31, 126976, 128960, 266305, 532610, 1065220, 4260880]
def pricesExtradc431656f214 : List (ℕ × ℕ) := [(3728256, 8), (7722816, 8), (7989150, 9), (7722845, 9), (7989120, 8), (3461952, 7), (3994560, 8), (1597824, 7), (8255424, 9), (7866270, 8)]
private theorem subdc431656f214_0 : localRefute wiresExtradc431656f214 3728256 7 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_1 : localRefute wiresExtradc431656f214 7722816 7 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_2 : localRefute wiresExtradc431656f214 7989150 8 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_3 : localRefute wiresExtradc431656f214 7722845 8 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_4 : localRefute wiresExtradc431656f214 7989120 7 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_5 : localRefute wiresExtradc431656f214 3461952 6 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_6 : localRefute wiresExtradc431656f214 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_7 : localRefute wiresExtradc431656f214 1597824 6 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_8 : localRefute wiresExtradc431656f214 8255424 8 1 := verifiedCut (by decide +kernel)
private theorem subdc431656f214_9 : localRefute wiresExtradc431656f214 7866270 7 1 := verifiedCut (by decide +kernel)
theorem validExtradc431656f214 : ∀ p ∈ pricesExtradc431656f214, localRefute wiresExtradc431656f214 p.1 (p.2-1) 1 := ball_cons subdc431656f214_0 (ball_cons subdc431656f214_1 (ball_cons subdc431656f214_2 (ball_cons subdc431656f214_3 (ball_cons subdc431656f214_4 (ball_cons subdc431656f214_5 (ball_cons subdc431656f214_6 (ball_cons subdc431656f214_7 (ball_cons subdc431656f214_8 (ball_cons subdc431656f214_9 (ball_nil))))))))))
def wordsExtradc431656f214 := inputWords wiresExtradc431656f214 8255455 5588165 pricesExtradc431656f214
def rootsExtradc431656f214 := initialStates wordsExtradc431656f214 0xfffffffffffffffffffffffff 0x820820820820820 0x8a18e28e28618a2 10
theorem settingsExtradc431656f214 : checkInputs wiresExtradc431656f214 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x8a18e28e28618a2 10 pricesExtradc431656f214 wordsExtradc431656f214 = true := by decide +kernel
def childdc431656f214B := rootsExtradc431656f214.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childdc431656f214U := rootsExtradc431656f214.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
