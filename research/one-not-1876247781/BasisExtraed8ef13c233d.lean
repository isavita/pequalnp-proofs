import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraed8ef13c233d : List ℕ := [23, 1472, 34078850, 272630800, 340788500, 385875968]
def pricesExtraed8ef13c233d : List (ℕ × ℕ) := [(391906752, 8), (6030807, 8), (374867328, 8), (1835456, 5), (5244180, 5), (357827925, 7), (340788480, 5), (5506389, 6), (119275968, 6), (357827904, 6)]
private theorem subed8ef13c233d_0 : localRefute wiresExtraed8ef13c233d 391906752 7 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_1 : localRefute wiresExtraed8ef13c233d 6030807 7 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_2 : localRefute wiresExtraed8ef13c233d 374867328 7 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_3 : localRefute wiresExtraed8ef13c233d 1835456 4 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_4 : localRefute wiresExtraed8ef13c233d 5244180 4 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_5 : localRefute wiresExtraed8ef13c233d 357827925 6 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_6 : localRefute wiresExtraed8ef13c233d 340788480 4 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_7 : localRefute wiresExtraed8ef13c233d 5506389 5 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_8 : localRefute wiresExtraed8ef13c233d 119275968 5 1 := verifiedCut (by decide +kernel)
private theorem subed8ef13c233d_9 : localRefute wiresExtraed8ef13c233d 357827904 5 1 := verifiedCut (by decide +kernel)
theorem validExtraed8ef13c233d : ∀ p ∈ pricesExtraed8ef13c233d, localRefute wiresExtraed8ef13c233d p.1 (p.2-1) 1 := ball_cons subed8ef13c233d_0 (ball_cons subed8ef13c233d_1 (ball_cons subed8ef13c233d_2 (ball_cons subed8ef13c233d_3 (ball_cons subed8ef13c233d_4 (ball_cons subed8ef13c233d_5 (ball_cons subed8ef13c233d_6 (ball_cons subed8ef13c233d_7 (ball_cons subed8ef13c233d_8 (ball_cons subed8ef13c233d_9 (ball_nil))))))))))
def wordsExtraed8ef13c233d := inputWords wiresExtraed8ef13c233d 391906775 122946757 pricesExtraed8ef13c233d
def rootsExtraed8ef13c233d := initialStates wordsExtraed8ef13c233d 0x7fffffffffffff 0x820820820820820 0x8e38e48a4921861 9
theorem settingsExtraed8ef13c233d : checkInputs wiresExtraed8ef13c233d 391906775 122946757 268960018 0x7fffffffffffff 0x820820820820820 0x8e38e48a4921861 9 pricesExtraed8ef13c233d wordsExtraed8ef13c233d = true := by decide +kernel
def childed8ef13c233dB := rootsExtraed8ef13c233d.flatMap (kidsLB 391906775 0x7fffffffffffff 0x820820820820820 8)
def childed8ef13c233dU := rootsExtraed8ef13c233d.flatMap (kidsLU 391906775 0x7fffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
