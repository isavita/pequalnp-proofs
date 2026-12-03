import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra7097db8cbda8 : List ℕ := [54, 221184, 14155776, 68174084, 272696336, 906502274]
def pricesExtra7097db8cbda8 : List (ℕ × ℕ) := [(838864050, 7), (13110450, 8), (839068850, 8), (851971250, 8), (637692326, 7), (10119552, 7), (920350080, 8), (14380470, 9), (369100182, 7), (852172850, 8)]
private theorem sub7097db8cbda8_0 : localRefute wiresExtra7097db8cbda8 838864050 6 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_1 : localRefute wiresExtra7097db8cbda8 13110450 7 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_2 : localRefute wiresExtra7097db8cbda8 839068850 7 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_3 : localRefute wiresExtra7097db8cbda8 851971250 7 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_4 : localRefute wiresExtra7097db8cbda8 637692326 6 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_5 : localRefute wiresExtra7097db8cbda8 10119552 6 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_6 : localRefute wiresExtra7097db8cbda8 920350080 7 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_7 : localRefute wiresExtra7097db8cbda8 14380470 8 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_8 : localRefute wiresExtra7097db8cbda8 369100182 6 1 := verifiedCut (by decide +kernel)
private theorem sub7097db8cbda8_9 : localRefute wiresExtra7097db8cbda8 852172850 7 1 := verifiedCut (by decide +kernel)
theorem validExtra7097db8cbda8 : ∀ p ∈ pricesExtra7097db8cbda8, localRefute wiresExtra7097db8cbda8 p.1 (p.2-1) 1 := ball_cons sub7097db8cbda8_0 (ball_cons sub7097db8cbda8_1 (ball_cons sub7097db8cbda8_2 (ball_cons sub7097db8cbda8_3 (ball_cons sub7097db8cbda8_4 (ball_cons sub7097db8cbda8_5 (ball_cons sub7097db8cbda8_6 (ball_cons sub7097db8cbda8_7 (ball_cons sub7097db8cbda8_8 (ball_cons sub7097db8cbda8_9 (ball_nil))))))))))
def wordsExtra7097db8cbda8 := inputWords wiresExtra7097db8cbda8 920350134 651248804 pricesExtra7097db8cbda8
def rootsExtra7097db8cbda8 := initialStates wordsExtra7097db8cbda8 0xffffffffffffffffffffffff 0x820820820820820 0x8a38628e38a28a3 10
theorem settingsExtra7097db8cbda8 : checkInputs wiresExtra7097db8cbda8 920350134 651248804 269101330 0xffffffffffffffffffffffff 0x820820820820820 0x8a38628e38a28a3 10 pricesExtra7097db8cbda8 wordsExtra7097db8cbda8 = true := by decide +kernel
def child7097db8cbda8B := rootsExtra7097db8cbda8.flatMap (kidsLB 920350134 0xffffffffffffffffffffffff 0x820820820820820 9)
def child7097db8cbda8U := rootsExtra7097db8cbda8.flatMap (kidsLU 920350134 0xffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
