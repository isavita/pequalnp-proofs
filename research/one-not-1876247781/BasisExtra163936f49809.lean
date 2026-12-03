import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra163936f49809 : List ℕ := [1856, 118784, 486539264, 1090523229, 8724185608, 17448371216]
def pricesExtra163936f49809 : List (ℕ × ℕ) := [(22548665685, 7), (31625170973, 8), (31625172800, 9), (31138633565, 8), (22900987200, 8), (22900987221, 8), (30534649600, 8), (31625054045, 7), (13958696973, 5), (486659933, 8)]
private theorem sub163936f49809_0 : localRefute wiresExtra163936f49809 22548665685 6 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_1 : localRefute wiresExtra163936f49809 31625170973 7 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_2 : localRefute wiresExtra163936f49809 31625172800 8 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_3 : localRefute wiresExtra163936f49809 31138633565 7 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_4 : localRefute wiresExtra163936f49809 22900987200 7 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_5 : localRefute wiresExtra163936f49809 22900987221 7 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_6 : localRefute wiresExtra163936f49809 30534649600 7 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_7 : localRefute wiresExtra163936f49809 31625054045 6 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_8 : localRefute wiresExtra163936f49809 13958696973 4 1 := verifiedCut (by decide +kernel)
private theorem sub163936f49809_9 : localRefute wiresExtra163936f49809 486659933 7 1 := verifiedCut (by decide +kernel)
theorem validExtra163936f49809 : ∀ p ∈ pricesExtra163936f49809, localRefute wiresExtra163936f49809 p.1 (p.2-1) 1 := ball_cons sub163936f49809_0 (ball_cons sub163936f49809_1 (ball_cons sub163936f49809_2 (ball_cons sub163936f49809_3 (ball_cons sub163936f49809_4 (ball_cons sub163936f49809_5 (ball_cons sub163936f49809_6 (ball_cons sub163936f49809_7 (ball_cons sub163936f49809_8 (ball_cons sub163936f49809_9 (ball_nil))))))))))
def wordsExtra163936f49809 := inputWords wiresExtra163936f49809 31625172829 1291928645 pricesExtra163936f49809
def rootsExtra163936f49809 := initialStates wordsExtra163936f49809 0xfffffffffffffffffffffffff 0x820820820820820 0x8a58e28a28a18a3 10
theorem settingsExtra163936f49809 : checkInputs wiresExtra163936f49809 31625172829 1291928645 30333244184 0xfffffffffffffffffffffffff 0x820820820820820 0x8a58e28a28a18a3 10 pricesExtra163936f49809 wordsExtra163936f49809 = true := by decide +kernel
def child163936f49809B := rootsExtra163936f49809.flatMap (kidsLB 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child163936f49809U := rootsExtra163936f49809.flatMap (kidsLU 31625172829 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
