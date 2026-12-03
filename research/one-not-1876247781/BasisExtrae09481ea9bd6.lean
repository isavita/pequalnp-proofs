import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrae09481ea9bd6 : List ℕ := [3, 130, 192]
def pricesExtrae09481ea9bd6 : List (ℕ × ℕ) := []
theorem validExtrae09481ea9bd6 : ∀ p ∈ pricesExtrae09481ea9bd6, localRefute wiresExtrae09481ea9bd6 p.1 (p.2-1) 0 := ball_nil
def wordsExtrae09481ea9bd6 := inputWords wiresExtrae09481ea9bd6 195 193 pricesExtrae09481ea9bd6
def rootsExtrae09481ea9bd6 := initialStates wordsExtrae09481ea9bd6 0x7 0x0 0x0 5
theorem settingsExtrae09481ea9bd6 : checkInputs wiresExtrae09481ea9bd6 195 193 2 0x7 0x0 0x0 5 pricesExtrae09481ea9bd6 wordsExtrae09481ea9bd6 = true := by decide +kernel
def childe09481ea9bd6B := rootsExtrae09481ea9bd6.flatMap (kidsLB 195 0x7 0x0 4)
def childe09481ea9bd6U := rootsExtrae09481ea9bd6.flatMap (kidsLU 195 0x7 0x0 4)
end PEqualNP.Outside.V_meta_124687__k15
