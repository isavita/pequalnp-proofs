import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraebbacb07829d : List ℕ := [3712, 237568, 973078528, 2181046402, 17448371216, 62411276808]
def pricesExtraebbacb07829d : List (ℕ × ℕ) := [(208050, 8), (63250108090, 8), (61069295672, 7), (62277267130, 8), (838864050, 7), (973319866, 9), (54526160050, 9), (61069069880, 7), (63250341946, 8), (973082298, 8)]
private theorem subebbacb07829d_0 : localRefute wiresExtraebbacb07829d 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_1 : localRefute wiresExtraebbacb07829d 63250108090 7 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_2 : localRefute wiresExtraebbacb07829d 61069295672 6 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_3 : localRefute wiresExtraebbacb07829d 62277267130 7 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_4 : localRefute wiresExtraebbacb07829d 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_5 : localRefute wiresExtraebbacb07829d 973319866 8 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_6 : localRefute wiresExtraebbacb07829d 54526160050 8 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_7 : localRefute wiresExtraebbacb07829d 61069069880 6 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_8 : localRefute wiresExtraebbacb07829d 63250341946 7 1 := verifiedCut (by decide +kernel)
private theorem subebbacb07829d_9 : localRefute wiresExtraebbacb07829d 973082298 7 1 := verifiedCut (by decide +kernel)
theorem validExtraebbacb07829d : ∀ p ∈ pricesExtraebbacb07829d, localRefute wiresExtraebbacb07829d p.1 (p.2-1) 1 := ball_cons subebbacb07829d_0 (ball_cons subebbacb07829d_1 (ball_cons subebbacb07829d_2 (ball_cons subebbacb07829d_3 (ball_cons subebbacb07829d_4 (ball_cons subebbacb07829d_5 (ball_cons subebbacb07829d_6 (ball_cons subebbacb07829d_7 (ball_cons subebbacb07829d_8 (ball_cons subebbacb07829d_9 (ball_nil))))))))))
def wordsExtraebbacb07829d := inputWords wiresExtraebbacb07829d 63250345658 704709792 pricesExtraebbacb07829d
def rootsExtraebbacb07829d := initialStates wordsExtraebbacb07829d 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28e18638a38a2 10
theorem settingsExtraebbacb07829d : checkInputs wiresExtraebbacb07829d 63250345658 704709792 62545635866 0x7ffffffffffffffffffffff 0x820820820820820 0x8a28e18638a38a2 10 pricesExtraebbacb07829d wordsExtraebbacb07829d = true := by decide +kernel
def childebbacb07829dB := rootsExtraebbacb07829d.flatMap (kidsLB 63250345658 0x7ffffffffffffffffffffff 0x820820820820820 9)
def childebbacb07829dU := rootsExtraebbacb07829d.flatMap (kidsLU 63250345658 0x7ffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
