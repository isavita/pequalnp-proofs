import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraf47917369192 : List ℕ := [3, 130, 192]
def pricesExtraf47917369192 : List (ℕ × ℕ) := []
theorem validExtraf47917369192 : ∀ p ∈ pricesExtraf47917369192, localRefute wiresExtraf47917369192 p.1 (p.2-1) 0 := ball_nil
def wordsExtraf47917369192 := inputWords wiresExtraf47917369192 195 193 pricesExtraf47917369192
def rootsExtraf47917369192 := initialStates wordsExtraf47917369192 0x7 0x0 0x0 6
theorem settingsExtraf47917369192 : checkInputs wiresExtraf47917369192 195 193 2 0x7 0x0 0x0 6 pricesExtraf47917369192 wordsExtraf47917369192 = true := by decide +kernel
def childf47917369192B := rootsExtraf47917369192.flatMap (kidsLB 195 0x7 0x0 5)
def childf47917369192U := rootsExtraf47917369192.flatMap (kidsLU 195 0x7 0x0 5)
end PEqualNP.Outside.V_meta_124687__k15
