import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf23cd0e410db : List ℕ := [520093696, 2181562496, 4363124992, 8726249984, 17452499968, 17452500928, 33285996544]
def pricesExtraf23cd0e410db : List (ℕ × ℕ) := [(16110060480, 7), (255591360, 7), (323749056, 6), (25087968704, 8), (29451093696, 8), (1835456, 5), (31632656192, 8), (16361718720, 8), (7635468736, 7), (24702092736, 7)]
private theorem subf23cd0e410db_0 : localRefute wiresExtraf23cd0e410db 16110060480 6 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_1 : localRefute wiresExtraf23cd0e410db 255591360 6 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_2 : localRefute wiresExtraf23cd0e410db 323749056 5 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_3 : localRefute wiresExtraf23cd0e410db 25087968704 7 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_4 : localRefute wiresExtraf23cd0e410db 29451093696 7 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_5 : localRefute wiresExtraf23cd0e410db 1835456 4 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_6 : localRefute wiresExtraf23cd0e410db 31632656192 7 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_7 : localRefute wiresExtraf23cd0e410db 16361718720 7 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_8 : localRefute wiresExtraf23cd0e410db 7635468736 6 1 := verifiedCut (by decide +kernel)
private theorem subf23cd0e410db_9 : localRefute wiresExtraf23cd0e410db 24702092736 6 1 := verifiedCut (by decide +kernel)
theorem validExtraf23cd0e410db : ∀ p ∈ pricesExtraf23cd0e410db, localRefute wiresExtraf23cd0e410db p.1 (p.2-1) 1 := ball_cons subf23cd0e410db_0 (ball_cons subf23cd0e410db_1 (ball_cons subf23cd0e410db_2 (ball_cons subf23cd0e410db_3 (ball_cons subf23cd0e410db_4 (ball_cons subf23cd0e410db_5 (ball_cons subf23cd0e410db_6 (ball_cons subf23cd0e410db_7 (ball_cons subf23cd0e410db_8 (ball_cons subf23cd0e410db_9 (ball_nil))))))))))
def wordsExtraf23cd0e410db := inputWords wiresExtraf23cd0e410db 33814218688 1330906304 pricesExtraf23cd0e410db
def rootsExtraf23cd0e410db := initialStates wordsExtraf23cd0e410db 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a29628a48e3 10
theorem settingsExtraf23cd0e410db : checkInputs wiresExtraf23cd0e410db 33814218688 1330906304 32483312384 0x7ffffffffffffffffffffffff 0x820820820820820 0x8e38a29628a48e3 10 pricesExtraf23cd0e410db wordsExtraf23cd0e410db = true := by decide +kernel
def childf23cd0e410dbB := rootsExtraf23cd0e410db.flatMap (kidsLB 33814218688 0x7ffffffffffffffffffffffff 0x820820820820820 9)
def childf23cd0e410dbU := rootsExtraf23cd0e410db.flatMap (kidsLU 33814218688 0x7ffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
