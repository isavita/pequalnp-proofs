import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf6e714945d2d : List ℕ := [61, 249856, 1074008065, 4296032260, 17184129040, 34368258080, 65498251264]
def pricesExtraf6e714945d2d : List (ℕ × ℕ) := [(48330362880, 8), (61218459648, 8), (6656025, 6), (15974460, 7), (31146233885, 8), (60144451640, 7), (61218459705, 8), (31146233856, 7), (64440483900, 8), (14909496, 6)]
private theorem subf6e714945d2d_0 : localRefute wiresExtraf6e714945d2d 48330362880 7 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_1 : localRefute wiresExtraf6e714945d2d 61218459648 7 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_2 : localRefute wiresExtraf6e714945d2d 6656025 5 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_3 : localRefute wiresExtraf6e714945d2d 15974460 6 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_4 : localRefute wiresExtraf6e714945d2d 31146233885 7 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_5 : localRefute wiresExtraf6e714945d2d 60144451640 6 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_6 : localRefute wiresExtraf6e714945d2d 61218459705 7 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_7 : localRefute wiresExtraf6e714945d2d 31146233856 6 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_8 : localRefute wiresExtraf6e714945d2d 64440483900 7 1 := verifiedCut (by decide +kernel)
private theorem subf6e714945d2d_9 : localRefute wiresExtraf6e714945d2d 14909496 5 1 := verifiedCut (by decide +kernel)
theorem validExtraf6e714945d2d : ∀ p ∈ pricesExtraf6e714945d2d, localRefute wiresExtraf6e714945d2d p.1 (p.2-1) 1 := ball_cons subf6e714945d2d_0 (ball_cons subf6e714945d2d_1 (ball_cons subf6e714945d2d_2 (ball_cons subf6e714945d2d_3 (ball_cons subf6e714945d2d_4 (ball_cons subf6e714945d2d_5 (ball_cons subf6e714945d2d_6 (ball_cons subf6e714945d2d_7 (ball_cons subf6e714945d2d_8 (ball_cons subf6e714945d2d_9 (ball_nil))))))))))
def wordsExtraf6e714945d2d := inputWords wiresExtraf6e714945d2d 65514491965 1087717413 pricesExtraf6e714945d2d
def rootsExtraf6e714945d2d := initialStates wordsExtraf6e714945d2d 0xfffffffffffffffffffffffff 0x820820820820820 0x9228e28e28e48a2 10
theorem settingsExtraf6e714945d2d : checkInputs wiresExtraf6e714945d2d 65514491965 1087717413 64426774552 0xfffffffffffffffffffffffff 0x820820820820820 0x9228e28e28e48a2 10 pricesExtraf6e714945d2d wordsExtraf6e714945d2d = true := by decide +kernel
def childf6e714945d2dB := rootsExtraf6e714945d2d.flatMap (kidsLB 65514491965 0xfffffffffffffffffffffffff 0x820820820820820 9)
def childf6e714945d2dU := rootsExtraf6e714945d2d.flatMap (kidsLU 65514491965 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
