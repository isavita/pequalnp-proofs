import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra4c060c156e13 : List ℕ := [352321536, 4362092544, 17448370176, 17448390656, 22548578304]
def pricesExtra4c060c156e13 : List (ℕ × ℕ) := [(22548664320, 5), (285282304, 4), (5452615680, 5), (5368729600, 4), (18253680640, 4), (352407552, 5), (18538893312, 5), (5452595200, 2), (21810462720, 3), (22900899840, 3)]
private theorem sub4c060c156e13_0 : localRefute wiresExtra4c060c156e13 22548664320 4 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_1 : localRefute wiresExtra4c060c156e13 285282304 3 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_2 : localRefute wiresExtra4c060c156e13 5452615680 4 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_3 : localRefute wiresExtra4c060c156e13 5368729600 3 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_4 : localRefute wiresExtra4c060c156e13 18253680640 3 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_5 : localRefute wiresExtra4c060c156e13 352407552 4 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_6 : localRefute wiresExtra4c060c156e13 18538893312 4 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_7 : localRefute wiresExtra4c060c156e13 5452595200 1 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_8 : localRefute wiresExtra4c060c156e13 21810462720 2 1 := verifiedCut (by decide +kernel)
private theorem sub4c060c156e13_9 : localRefute wiresExtra4c060c156e13 22900899840 2 1 := verifiedCut (by decide +kernel)
theorem validExtra4c060c156e13 : ∀ p ∈ pricesExtra4c060c156e13, localRefute wiresExtra4c060c156e13 p.1 (p.2-1) 1 := ball_cons sub4c060c156e13_0 (ball_cons sub4c060c156e13_1 (ball_cons sub4c060c156e13_2 (ball_cons sub4c060c156e13_3 (ball_cons sub4c060c156e13_4 (ball_cons sub4c060c156e13_5 (ball_cons sub4c060c156e13_6 (ball_cons sub4c060c156e13_7 (ball_cons sub4c060c156e13_8 (ball_cons sub4c060c156e13_9 (ball_nil))))))))))
def wordsExtra4c060c156e13 := inputWords wiresExtra4c060c156e13 22900985856 1157709824 pricesExtra4c060c156e13
def rootsExtra4c060c156e13 := initialStates wordsExtra4c060c156e13 0xfffff 0x820820820820820 0x9249628a38e28e2 7
theorem settingsExtra4c060c156e13 : checkInputs wiresExtra4c060c156e13 22900985856 1157709824 21743276032 0xfffff 0x820820820820820 0x9249628a38e28e2 7 pricesExtra4c060c156e13 wordsExtra4c060c156e13 = true := by decide +kernel
def child4c060c156e13B := rootsExtra4c060c156e13.flatMap (kidsLB 22900985856 0xfffff 0x820820820820820 6)
def child4c060c156e13U := rootsExtra4c060c156e13.flatMap (kidsLU 22900985856 0xfffff 0x820820820820820 6)
end PEqualNP.Outside.V_meta_124687__k15
