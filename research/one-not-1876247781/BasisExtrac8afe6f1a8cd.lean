import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac8afe6f1a8cd : List ℕ := [1856, 118784, 486539264, 1090785344, 4363141376, 17452565504, 31138512896]
def pricesExtrac8afe6f1a8cd : List (ℕ × ℕ) := [(494262080, 9), (31632773120, 9), (31632656192, 8), (426086400, 6), (477103872, 6), (26178748416, 5), (3461952, 6), (31146235712, 8), (13962104832, 6), (26850201600, 6)]
private theorem subc8afe6f1a8cd_0 : localRefute wiresExtrac8afe6f1a8cd 494262080 8 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_1 : localRefute wiresExtrac8afe6f1a8cd 31632773120 8 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_2 : localRefute wiresExtrac8afe6f1a8cd 31632656192 7 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_3 : localRefute wiresExtrac8afe6f1a8cd 426086400 5 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_4 : localRefute wiresExtrac8afe6f1a8cd 477103872 5 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_5 : localRefute wiresExtrac8afe6f1a8cd 26178748416 4 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_6 : localRefute wiresExtrac8afe6f1a8cd 3461952 5 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_7 : localRefute wiresExtrac8afe6f1a8cd 31146235712 7 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_8 : localRefute wiresExtrac8afe6f1a8cd 13962104832 5 1 := verifiedCut (by decide +kernel)
private theorem subc8afe6f1a8cd_9 : localRefute wiresExtrac8afe6f1a8cd 26850201600 5 1 := verifiedCut (by decide +kernel)
theorem validExtrac8afe6f1a8cd : ∀ p ∈ pricesExtrac8afe6f1a8cd, localRefute wiresExtrac8afe6f1a8cd p.1 (p.2-1) 1 := ball_cons subc8afe6f1a8cd_0 (ball_cons subc8afe6f1a8cd_1 (ball_cons subc8afe6f1a8cd_2 (ball_cons subc8afe6f1a8cd_3 (ball_cons subc8afe6f1a8cd_4 (ball_cons subc8afe6f1a8cd_5 (ball_cons subc8afe6f1a8cd_6 (ball_cons subc8afe6f1a8cd_7 (ball_cons subc8afe6f1a8cd_8 (ball_cons subc8afe6f1a8cd_9 (ball_nil))))))))))
def wordsExtrac8afe6f1a8cd := inputWords wiresExtrac8afe6f1a8cd 31632774976 1297433664 pricesExtrac8afe6f1a8cd
def rootsExtrac8afe6f1a8cd := initialStates wordsExtrac8afe6f1a8cd 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248a4964922861 10
theorem settingsExtrac8afe6f1a8cd : checkInputs wiresExtrac8afe6f1a8cd 31632774976 1297433664 30335341312 0x7ffffffffffffffffffffffff 0x820820820820820 0x9248a4964922861 10 pricesExtrac8afe6f1a8cd wordsExtrac8afe6f1a8cd = true := by decide +kernel
def childc8afe6f1a8cdB := rootsExtrac8afe6f1a8cd.flatMap (kidsLB 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childc8afe6f1a8cdU := rootsExtrac8afe6f1a8cd.flatMap (kidsLU 31632774976 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
