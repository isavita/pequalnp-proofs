import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrada4bf4548627 : List ℕ := [118784, 486539264, 1090523136, 17448370176, 26172555264]
def pricesExtrada4bf4548627 : List (ℕ × ℕ) := [(30534647808, 7), (13958696960, 5), (5452615680, 5), (14176800768, 6), (31138631680, 6), (5368729600, 4), (27263078400, 6), (402751488, 4), (486658048, 6), (22900985856, 6)]
private theorem subda4bf4548627_0 : localRefute wiresExtrada4bf4548627 30534647808 6 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_1 : localRefute wiresExtrada4bf4548627 13958696960 4 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_2 : localRefute wiresExtrada4bf4548627 5452615680 4 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_3 : localRefute wiresExtrada4bf4548627 14176800768 5 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_4 : localRefute wiresExtrada4bf4548627 31138631680 5 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_5 : localRefute wiresExtrada4bf4548627 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_6 : localRefute wiresExtrada4bf4548627 27263078400 5 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_7 : localRefute wiresExtrada4bf4548627 402751488 3 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_8 : localRefute wiresExtrada4bf4548627 486658048 5 1 := verifiedCut (by decide +kernel)
private theorem subda4bf4548627_9 : localRefute wiresExtrada4bf4548627 22900985856 5 1 := verifiedCut (by decide +kernel)
theorem validExtrada4bf4548627 : ∀ p ∈ pricesExtrada4bf4548627, localRefute wiresExtrada4bf4548627 p.1 (p.2-1) 1 := ball_cons subda4bf4548627_0 (ball_cons subda4bf4548627_1 (ball_cons subda4bf4548627_2 (ball_cons subda4bf4548627_3 (ball_cons subda4bf4548627_4 (ball_cons subda4bf4548627_5 (ball_cons subda4bf4548627_6 (ball_cons subda4bf4548627_7 (ball_cons subda4bf4548627_8 (ball_cons subda4bf4548627_9 (ball_nil))))))))))
def wordsExtrada4bf4548627 := inputWords wiresExtrada4bf4548627 31625170944 1291927552 pricesExtrada4bf4548627
def rootsExtrada4bf4548627 := initialStates wordsExtrada4bf4548627 0xfffffffff 0x820820820820820 0x8a29229228a38e1 8
theorem settingsExtrada4bf4548627 : checkInputs wiresExtrada4bf4548627 31625170944 1291927552 30333243392 0xfffffffff 0x820820820820820 0x8a29229228a38e1 8 pricesExtrada4bf4548627 wordsExtrada4bf4548627 = true := by decide +kernel
def childda4bf4548627B := rootsExtrada4bf4548627.flatMap (kidsLB 31625170944 0xfffffffff 0x820820820820820 7)
def childda4bf4548627U := rootsExtrada4bf4548627.flatMap (kidsLU 31625170944 0xfffffffff 0x820820820820820 7)
end PEqualNP.Outside.V_meta_124687__k15
