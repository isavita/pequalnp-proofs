import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrab49f8b428dc4 : List ℕ := [29, 1856, 118784, 4362092804, 8724185608, 17448371216, 18538894417, 31138512896]
def pricesExtrab49f8b428dc4 : List (ℕ × ℕ) := [(285283392, 5), (22900985856, 7), (419534425, 8), (27263080000, 8), (486659904, 8), (352408896, 7), (419534400, 7), (22900987200, 8), (31625172800, 9), (285282304, 4)]
private theorem subb49f8b428dc4_0 : localRefute wiresExtrab49f8b428dc4 285283392 4 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_1 : localRefute wiresExtrab49f8b428dc4 22900985856 6 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_2 : localRefute wiresExtrab49f8b428dc4 419534425 7 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_3 : localRefute wiresExtrab49f8b428dc4 27263080000 7 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_4 : localRefute wiresExtrab49f8b428dc4 486659904 7 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_5 : localRefute wiresExtrab49f8b428dc4 352408896 6 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_6 : localRefute wiresExtrab49f8b428dc4 419534400 6 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_7 : localRefute wiresExtrab49f8b428dc4 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_8 : localRefute wiresExtrab49f8b428dc4 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem subb49f8b428dc4_9 : localRefute wiresExtrab49f8b428dc4 285282304 3 1 := verifiedCut (by decide +kernel)
theorem validExtrab49f8b428dc4 : ∀ p ∈ pricesExtrab49f8b428dc4, localRefute wiresExtrab49f8b428dc4 p.1 (p.2-1) 1 := ball_cons subb49f8b428dc4_0 (ball_cons subb49f8b428dc4_1 (ball_cons subb49f8b428dc4_2 (ball_cons subb49f8b428dc4_3 (ball_cons subb49f8b428dc4_4 (ball_cons subb49f8b428dc4_5 (ball_cons subb49f8b428dc4_6 (ball_cons subb49f8b428dc4_7 (ball_cons subb49f8b428dc4_8 (ball_cons subb49f8b428dc4_9 (ball_nil))))))))))
def wordsExtrab49f8b428dc4 := inputWords wiresExtrab49f8b428dc4 31625172829 1291928645 pricesExtrab49f8b428dc4
def rootsExtrab49f8b428dc4 := initialStates wordsExtrab49f8b428dc4 0xfffffffffffffffffffffffff 0x820820820820820 0x9a18a38e28a28e5 10
theorem settingsExtrab49f8b428dc4 : checkInputs wiresExtrab49f8b428dc4 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x9a18a38e28a28e5 10 pricesExtrab49f8b428dc4 wordsExtrab49f8b428dc4 = true := by decide +kernel
def childb49f8b428dc4B := rootsExtrab49f8b428dc4.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childb49f8b428dc4U := rootsExtrab49f8b428dc4.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
