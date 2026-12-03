import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra2ae6b7682fce : List ℕ := [6, 260, 384]
def pricesExtra2ae6b7682fce : List (ℕ × ℕ) := []
theorem validExtra2ae6b7682fce : ∀ p ∈ pricesExtra2ae6b7682fce, localRefute wiresExtra2ae6b7682fce p.1 (p.2-1) 0 := ball_nil
def wordsExtra2ae6b7682fce := inputWords wiresExtra2ae6b7682fce 390 132 pricesExtra2ae6b7682fce
def rootsExtra2ae6b7682fce := initialStates wordsExtra2ae6b7682fce 0xf 0x0 0x0 6
theorem settingsExtra2ae6b7682fce : checkInputs wiresExtra2ae6b7682fce 390 132 258 0xf 0x0 0x0 6 pricesExtra2ae6b7682fce wordsExtra2ae6b7682fce = true := by decide +kernel
def child2ae6b7682fceB := rootsExtra2ae6b7682fce.flatMap (kidsLB 390 0xf 0x0 5)
def child2ae6b7682fceU := rootsExtra2ae6b7682fce.flatMap (kidsLU 390 0xf 0x0 5)
end PEqualNP.Outside.V_meta_124687__k15
