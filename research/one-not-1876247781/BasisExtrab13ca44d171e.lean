import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab13ca44d171e : List ℕ := [3968, 253952, 532610, 2130440, 4260880, 16269572]
def pricesExtrab13ca44d171e : List (ℕ × ℕ) := [(13847860, 8), (208050, 8), (14380470, 9), (16256958, 8), (12250030, 8), (16506942, 8), (13110450, 7), (15445690, 9), (249660, 8), (10119590, 7)]
private theorem subb13ca44d171e_0 : localRefute wiresExtrab13ca44d171e 13847860 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_1 : localRefute wiresExtrab13ca44d171e 208050 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_2 : localRefute wiresExtrab13ca44d171e 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_3 : localRefute wiresExtrab13ca44d171e 16256958 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_4 : localRefute wiresExtrab13ca44d171e 12250030 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_5 : localRefute wiresExtrab13ca44d171e 16506942 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_6 : localRefute wiresExtrab13ca44d171e 13110450 6 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_7 : localRefute wiresExtrab13ca44d171e 15445690 8 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_8 : localRefute wiresExtrab13ca44d171e 249660 7 1 := verifiedCut (by decide +kernel)
private theorem subb13ca44d171e_9 : localRefute wiresExtrab13ca44d171e 10119590 6 1 := verifiedCut (by decide +kernel)
theorem validExtrab13ca44d171e : ∀ p ∈ pricesExtrab13ca44d171e, localRefute wiresExtrab13ca44d171e p.1 (p.2-1) 1 := ball_cons subb13ca44d171e_0 (ball_cons subb13ca44d171e_1 (ball_cons subb13ca44d171e_2 (ball_cons subb13ca44d171e_3 (ball_cons subb13ca44d171e_4 (ball_cons subb13ca44d171e_5 (ball_cons subb13ca44d171e_6 (ball_cons subb13ca44d171e_7 (ball_cons subb13ca44d171e_8 (ball_cons subb13ca44d171e_9 (ball_nil))))))))))
def wordsExtrab13ca44d171e := inputWords wiresExtrab13ca44d171e 16510910 13714596 pricesExtrab13ca44d171e
def rootsExtrab13ca44d171e := initialStates wordsExtrab13ca44d171e 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28638a28a18a2 10
theorem settingsExtrab13ca44d171e : checkInputs wiresExtrab13ca44d171e 16510910 13714596 2796314 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e28638a28a18a2 10 pricesExtrab13ca44d171e wordsExtrab13ca44d171e = true := by decide +kernel
def childb13ca44d171eB := rootsExtrab13ca44d171e.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childb13ca44d171eU := rootsExtrab13ca44d171e.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
