import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab8e9b9d320ab : List ℕ := [1856, 118784, 7602176, 17043521, 68174084, 136348168, 272696336, 272696349]
def pricesExtrab8e9b9d320ab : List (ℕ × ℕ) := [(419534425, 7), (469878556, 7), (218157888, 6), (494143325, 8), (494260253, 8), (426086400, 7), (477103872, 7), (221565773, 8), (486659933, 8), (426086425, 7)]
private theorem subb8e9b9d320ab_0 : localRefute wiresExtrab8e9b9d320ab 419534425 6 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_1 : localRefute wiresExtrab8e9b9d320ab 469878556 6 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_2 : localRefute wiresExtrab8e9b9d320ab 218157888 5 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_3 : localRefute wiresExtrab8e9b9d320ab 494143325 7 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_4 : localRefute wiresExtrab8e9b9d320ab 494260253 7 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_5 : localRefute wiresExtrab8e9b9d320ab 426086400 6 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_6 : localRefute wiresExtrab8e9b9d320ab 477103872 6 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_7 : localRefute wiresExtrab8e9b9d320ab 221565773 7 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_8 : localRefute wiresExtrab8e9b9d320ab 486659933 7 1 := verifiedCut (by decide +kernel)
private theorem subb8e9b9d320ab_9 : localRefute wiresExtrab8e9b9d320ab 426086425 6 1 := verifiedCut (by decide +kernel)
theorem validExtrab8e9b9d320ab : ∀ p ∈ pricesExtrab8e9b9d320ab, localRefute wiresExtrab8e9b9d320ab p.1 (p.2-1) 1 := ball_cons subb8e9b9d320ab_0 (ball_cons subb8e9b9d320ab_1 (ball_cons subb8e9b9d320ab_2 (ball_cons subb8e9b9d320ab_3 (ball_cons subb8e9b9d320ab_4 (ball_cons subb8e9b9d320ab_5 (ball_cons subb8e9b9d320ab_6 (ball_cons subb8e9b9d320ab_7 (ball_cons subb8e9b9d320ab_8 (ball_cons subb8e9b9d320ab_9 (ball_nil))))))))))
def wordsExtrab8e9b9d320ab := inputWords wiresExtrab8e9b9d320ab 494262109 223691845 pricesExtrab8e9b9d320ab
def rootsExtrab8e9b9d320ab := initialStates wordsExtrab8e9b9d320ab 0xffffffffffffffffffffffff 0x820820820820820 0x8e28a38e28a48e3 10
theorem settingsExtrab8e9b9d320ab : checkInputs wiresExtrab8e9b9d320ab 494262109 223691845 270570264 0xffffffffffffffffffffffff 0x820820820820820 0x8e28a38e28a48e3 10 pricesExtrab8e9b9d320ab wordsExtrab8e9b9d320ab = true := by decide +kernel
def childb8e9b9d320abB := rootsExtrab8e9b9d320ab.flatMap (kidsLB 494262109 0xffffffffffffffffffffffff 0x820820820820820 9)
def childb8e9b9d320abU := rootsExtrab8e9b9d320ab.flatMap (kidsLU 494262109 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
