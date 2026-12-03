import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrafbcca1f30564 : List ℕ := [31, 1984, 126976, 389185, 532610, 1065220, 4260880]
def pricesExtrafbcca1f30564 : List (ℕ × ℕ) := [(3461952, 7), (6656025, 7), (7866270, 8), (3994560, 8), (7722845, 8), (7190235, 8), (7604061, 7), (8128479, 8), (8255424, 8), (7341852, 6)]
private theorem subfbcca1f30564_0 : localRefute wiresExtrafbcca1f30564 3461952 6 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_1 : localRefute wiresExtrafbcca1f30564 6656025 6 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_2 : localRefute wiresExtrafbcca1f30564 7866270 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_3 : localRefute wiresExtrafbcca1f30564 3994560 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_4 : localRefute wiresExtrafbcca1f30564 7722845 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_5 : localRefute wiresExtrafbcca1f30564 7190235 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_6 : localRefute wiresExtrafbcca1f30564 7604061 6 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_7 : localRefute wiresExtrafbcca1f30564 8128479 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_8 : localRefute wiresExtrafbcca1f30564 8255424 7 1 := verifiedCut (by decide +kernel)
private theorem subfbcca1f30564_9 : localRefute wiresExtrafbcca1f30564 7341852 5 1 := verifiedCut (by decide +kernel)
theorem validExtrafbcca1f30564 : ∀ p ∈ pricesExtrafbcca1f30564, localRefute wiresExtrafbcca1f30564 p.1 (p.2-1) 1 := ball_cons subfbcca1f30564_0 (ball_cons subfbcca1f30564_1 (ball_cons subfbcca1f30564_2 (ball_cons subfbcca1f30564_3 (ball_cons subfbcca1f30564_4 (ball_cons subfbcca1f30564_5 (ball_cons subfbcca1f30564_6 (ball_cons subfbcca1f30564_7 (ball_cons subfbcca1f30564_8 (ball_cons subfbcca1f30564_9 (ball_nil))))))))))
def wordsExtrafbcca1f30564 := inputWords wiresExtrafbcca1f30564 8255455 5588165 pricesExtrafbcca1f30564
def rootsExtrafbcca1f30564 := initialStates wordsExtrafbcca1f30564 0xfffffffffffffffffffffffff 0x820820820820820 0x9228a38a28a28e3 10
theorem settingsExtrafbcca1f30564 : checkInputs wiresExtrafbcca1f30564 8255455 5588165 2667290 0xfffffffffffffffffffffffff 0x820820820820820 0x9228a38a28a28e3 10 pricesExtrafbcca1f30564 wordsExtrafbcca1f30564 = true := by decide +kernel
def childfbcca1f30564B := rootsExtrafbcca1f30564.flatMap (kidsLB 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childfbcca1f30564U := rootsExtrafbcca1f30564.flatMap (kidsLU 8255455 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
