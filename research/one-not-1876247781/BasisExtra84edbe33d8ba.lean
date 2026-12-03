import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra84edbe33d8ba : List ℕ := [29, 1856, 118784, 1074008129, 4296032516, 17184130064, 31138631680]
def pricesExtra84edbe33d8ba : List (ℕ × ℕ) := [(13962104832, 7), (31146233885, 9), (31146235712, 9), (26850201600, 7), (31146233856, 8), (13962105664, 8), (26850201625, 8), (7341852, 6), (31146116957, 8), (30072227612, 8)]
private theorem sub84edbe33d8ba_0 : localRefute wiresExtra84edbe33d8ba 13962104832 6 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_1 : localRefute wiresExtra84edbe33d8ba 31146233885 8 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_2 : localRefute wiresExtra84edbe33d8ba 31146235712 8 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_3 : localRefute wiresExtra84edbe33d8ba 26850201600 6 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_4 : localRefute wiresExtra84edbe33d8ba 31146233856 7 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_5 : localRefute wiresExtra84edbe33d8ba 13962105664 7 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_6 : localRefute wiresExtra84edbe33d8ba 26850201625 7 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_7 : localRefute wiresExtra84edbe33d8ba 7341852 5 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_8 : localRefute wiresExtra84edbe33d8ba 31146116957 7 1 := verifiedCut (by decide +kernel)
private theorem sub84edbe33d8ba_9 : localRefute wiresExtra84edbe33d8ba 30072227612 7 1 := verifiedCut (by decide +kernel)
theorem validExtra84edbe33d8ba : ∀ p ∈ pricesExtra84edbe33d8ba, localRefute wiresExtra84edbe33d8ba p.1 (p.2-1) 1 := ball_cons sub84edbe33d8ba_0 (ball_cons sub84edbe33d8ba_1 (ball_cons sub84edbe33d8ba_2 (ball_cons sub84edbe33d8ba_3 (ball_cons sub84edbe33d8ba_4 (ball_cons sub84edbe33d8ba_5 (ball_cons sub84edbe33d8ba_6 (ball_cons sub84edbe33d8ba_7 (ball_cons sub84edbe33d8ba_8 (ball_cons sub84edbe33d8ba_9 (ball_nil))))))))))
def wordsExtra84edbe33d8ba := inputWords wiresExtra84edbe33d8ba 31146235741 1079329861 pricesExtra84edbe33d8ba
def rootsExtra84edbe33d8ba := initialStates wordsExtra84edbe33d8ba 0xfffffffffffffffffffffffff 0x820820820820820 0x8a29228a28e1863 10
theorem settingsExtra84edbe33d8ba : checkInputs wiresExtra84edbe33d8ba 31146235741 1079329861 30066905880 0xfffffffffffffffffffffffff 0x820820820820820 0x8a29228a28e1863 10 pricesExtra84edbe33d8ba wordsExtra84edbe33d8ba = true := by decide +kernel
def child84edbe33d8baB := rootsExtra84edbe33d8ba.flatMap (kidsLB 31146235741 0xfffffffffffffffffffffffff 0x820820820820820 9)
def child84edbe33d8baU := rootsExtra84edbe33d8ba.flatMap (kidsLU 31146235741 0xfffffffffffffffffffffffff 0x820820820820820 9)
end PEqualNP.Outside.V_meta_124687__k15
