import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac7de897c456c : List ℕ := [1408, 90112, 369098752, 17448371200, 19629417600]
def pricesExtrac7de897c456c : List (ℕ × ℕ) := [(23991508992, 7), (369190272, 7), (6442475904, 4), (19629417600, 5), (302063616, 4), (23622411648, 5), (91520, 5), (100688256, 5), (6543139200, 5), (19629416448, 4)]
private theorem subc7de897c456c_0 : localRefute wiresExtrac7de897c456c 23991508992 6 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_1 : localRefute wiresExtrac7de897c456c 369190272 6 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_2 : localRefute wiresExtrac7de897c456c 6442475904 3 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_3 : localRefute wiresExtrac7de897c456c 19629417600 4 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_4 : localRefute wiresExtrac7de897c456c 302063616 3 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_5 : localRefute wiresExtrac7de897c456c 23622411648 4 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_6 : localRefute wiresExtrac7de897c456c 91520 4 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_7 : localRefute wiresExtrac7de897c456c 100688256 4 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_8 : localRefute wiresExtrac7de897c456c 6543139200 4 1 := verifiedCut (by decide +kernel)
private theorem subc7de897c456c_9 : localRefute wiresExtrac7de897c456c 19629416448 3 1 := verifiedCut (by decide +kernel)
theorem validExtrac7de897c456c : ∀ p ∈ pricesExtrac7de897c456c, localRefute wiresExtrac7de897c456c p.1 (p.2-1) 1 := ball_cons subc7de897c456c_0 (ball_cons subc7de897c456c_1 (ball_cons subc7de897c456c_2 (ball_cons subc7de897c456c_3 (ball_cons subc7de897c456c_4 (ball_cons subc7de897c456c_5 (ball_cons subc7de897c456c_6 (ball_cons subc7de897c456c_7 (ball_cons subc7de897c456c_8 (ball_cons subc7de897c456c_9 (ball_nil))))))))))
def wordsExtrac7de897c456c := inputWords wiresExtrac7de897c456c 23991510400 100746368 pricesExtrac7de897c456c
def rootsExtrac7de897c456c := initialStates wordsExtrac7de897c456c 0xfffffffff 0x820820820820820 0x9238e38e48e4861 8
theorem settingsExtrac7de897c456c : checkInputs wiresExtrac7de897c456c 23991510400 100746368 23890764032 0xfffffffff 0x820820820820820 0x9238e38e48e4861 8 pricesExtrac7de897c456c wordsExtrac7de897c456c = true := by decide +kernel
def childc7de897c456cB := rootsExtrac7de897c456c.flatMap (kidsLB 23991510400 0xfffffffff 0x820820820820820 7)
def childc7de897c456cU := rootsExtrac7de897c456c.flatMap (kidsLU 23991510400 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
