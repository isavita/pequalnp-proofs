import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraab15261a07ab : List ℕ := [58, 973078528, 2181038210, 17448305680, 62411244040]
def pricesExtraab15261a07ab : List (ℕ × ℕ) := [(61069069880, 8), (838864050, 8), (63250108032, 7), (939527736, 7), (54525955250, 8), (973082298, 8), (45097159338, 5), (51539610672, 5), (2210, 4), (805309440, 4)]
private theorem subab15261a07ab_0 : localRefute wiresExtraab15261a07ab 61069069880 7 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_1 : localRefute wiresExtraab15261a07ab 838864050 7 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_2 : localRefute wiresExtraab15261a07ab 63250108032 6 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_3 : localRefute wiresExtraab15261a07ab 939527736 6 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_4 : localRefute wiresExtraab15261a07ab 54525955250 7 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_5 : localRefute wiresExtraab15261a07ab 973082298 7 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_6 : localRefute wiresExtraab15261a07ab 45097159338 4 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_7 : localRefute wiresExtraab15261a07ab 51539610672 4 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_8 : localRefute wiresExtraab15261a07ab 2210 3 1 := verifiedCut (by decide +kernel)
private theorem subab15261a07ab_9 : localRefute wiresExtraab15261a07ab 805309440 3 1 := verifiedCut (by decide +kernel)
theorem validExtraab15261a07ab : ∀ p ∈ pricesExtraab15261a07ab, localRefute wiresExtraab15261a07ab p.1 (p.2-1) 1 := ball_cons subab15261a07ab_0 (ball_cons subab15261a07ab_1 (ball_cons subab15261a07ab_2 (ball_cons subab15261a07ab_3 (ball_cons subab15261a07ab_4 (ball_cons subab15261a07ab_5 (ball_cons subab15261a07ab_6 (ball_cons subab15261a07ab_7 (ball_cons subab15261a07ab_8 (ball_cons subab15261a07ab_9 (ball_nil))))))))))
def wordsExtraab15261a07ab := inputWords wiresExtraab15261a07ab 63250108090 704644256 pricesExtraab15261a07ab
def rootsExtraab15261a07ab := initialStates wordsExtraab15261a07ab 0xfffffffffffffff 0x820820820820820 0x9659248618a2861 9
theorem settingsExtraab15261a07ab : checkInputs wiresExtraab15261a07ab 63250108090 704644256 62545463834 0xfffffffffffffff 0x820820820820820 0x9659248618a2861 9 pricesExtraab15261a07ab wordsExtraab15261a07ab = true := by decide +kernel
def childab15261a07abB := rootsExtraab15261a07ab.flatMap (kidsLB 63250108090 0xfffffffffffffff 0x820820820820820 8)
def childab15261a07abU := rootsExtraab15261a07ab.flatMap (kidsLU 63250108090 0xfffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
