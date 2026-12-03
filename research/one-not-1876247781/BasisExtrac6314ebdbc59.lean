import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac6314ebdbc59 : List ℕ := [3008, 192512, 1074008128, 2148016256, 4296032512, 34368260096, 50465865728]
def pricesExtrac6314ebdbc59 : List (ℕ × ℕ) := [(3994560, 8), (48330362880, 8), (11983680, 8), (49404373888, 8), (46182349504, 8), (13962105664, 7), (12249984, 7), (16110121920, 8), (11451072, 7), (48330365760, 8)]
private theorem subc6314ebdbc59_0 : localRefute wiresExtrac6314ebdbc59 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_1 : localRefute wiresExtrac6314ebdbc59 48330362880 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_2 : localRefute wiresExtrac6314ebdbc59 11983680 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_3 : localRefute wiresExtrac6314ebdbc59 49404373888 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_4 : localRefute wiresExtrac6314ebdbc59 46182349504 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_5 : localRefute wiresExtrac6314ebdbc59 13962105664 6 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_6 : localRefute wiresExtrac6314ebdbc59 12249984 6 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_7 : localRefute wiresExtrac6314ebdbc59 16110121920 7 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_8 : localRefute wiresExtrac6314ebdbc59 11451072 6 1 := verifiedCut (by decide +kernel)
private theorem subc6314ebdbc59_9 : localRefute wiresExtrac6314ebdbc59 48330365760 7 1 := verifiedCut (by decide +kernel)
theorem validExtrac6314ebdbc59 : ∀ p ∈ pricesExtrac6314ebdbc59, localRefute wiresExtrac6314ebdbc59 p.1 (p.2-1) 1 := ball_cons subc6314ebdbc59_0 (ball_cons subc6314ebdbc59_1 (ball_cons subc6314ebdbc59_2 (ball_cons subc6314ebdbc59_3 (ball_cons subc6314ebdbc59_4 (ball_cons subc6314ebdbc59_5 (ball_cons subc6314ebdbc59_6 (ball_cons subc6314ebdbc59_7 (ball_cons subc6314ebdbc59_8 (ball_cons subc6314ebdbc59_9 (ball_nil))))))))))
def wordsExtrac6314ebdbc59 := inputWords wiresExtrac6314ebdbc59 50478382016 1083457728 pricesExtrac6314ebdbc59
def rootsExtrac6314ebdbc59 := initialStates wordsExtrac6314ebdbc59 0x7ffffffffffffffffffffff 0x820820820820820 0x8a38a38e28a28a2 10
theorem settingsExtrac6314ebdbc59 : checkInputs wiresExtrac6314ebdbc59 50478382016 1083457728 49394924288 0x7ffffffffffffffffffffff 0x820820820820820 0x8a38a38e28a28a2 10 pricesExtrac6314ebdbc59 wordsExtrac6314ebdbc59 = true := by decide +kernel
def childc6314ebdbc59B := rootsExtrac6314ebdbc59.flatMap (kidsLB 50478382016 0x7ffffffffffffffffffffff 0x820820820820820 9)
def childc6314ebdbc59U := rootsExtrac6314ebdbc59.flatMap (kidsLU 50478382016 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
