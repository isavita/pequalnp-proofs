import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra12bcc6742b59 : List ℕ := [3392, 217088, 4362092800, 17448371200, 35249063936, 56908316672]
def pricesExtra12bcc6742b59 : List (ℕ × ℕ) := [(57797726208, 8), (889412928, 8), (53435636800, 8), (22548665664, 7), (40349358400, 7), (57797512512, 7), (620910912, 6), (40349356032, 6), (53435633664, 6), (822287424, 6)]
private theorem sub12bcc6742b59_0 : localRefute wiresExtra12bcc6742b59 57797726208 7 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_1 : localRefute wiresExtra12bcc6742b59 889412928 7 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_2 : localRefute wiresExtra12bcc6742b59 53435636800 7 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_3 : localRefute wiresExtra12bcc6742b59 22548665664 6 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_4 : localRefute wiresExtra12bcc6742b59 40349358400 6 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_5 : localRefute wiresExtra12bcc6742b59 57797512512 6 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_6 : localRefute wiresExtra12bcc6742b59 620910912 5 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_7 : localRefute wiresExtra12bcc6742b59 40349356032 5 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_8 : localRefute wiresExtra12bcc6742b59 53435633664 5 1 := verifiedCut (by decide +kernel)
private theorem sub12bcc6742b59_9 : localRefute wiresExtra12bcc6742b59 822287424 5 1 := verifiedCut (by decide +kernel)
theorem validExtra12bcc6742b59 : ∀ p ∈ pricesExtra12bcc6742b59, localRefute wiresExtra12bcc6742b59 p.1 (p.2-1) 1 := ball_cons sub12bcc6742b59_0 (ball_cons sub12bcc6742b59_1 (ball_cons sub12bcc6742b59_2 (ball_cons sub12bcc6742b59_3 (ball_cons sub12bcc6742b59_4 (ball_cons sub12bcc6742b59_5 (ball_cons sub12bcc6742b59_6 (ball_cons sub12bcc6742b59_7 (ball_cons sub12bcc6742b59_8 (ball_cons sub12bcc6742b59_9 (ball_nil))))))))))
def wordsExtra12bcc6742b59 := inputWords wiresExtra12bcc6742b59 57797729600 1694581824 pricesExtra12bcc6742b59
def rootsExtra12bcc6742b59 := initialStates wordsExtra12bcc6742b59 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9
theorem settingsExtra12bcc6742b59 : checkInputs wiresExtra12bcc6742b59 57797729600 1694581824 56103147776 0xffffffffffffffff 0x820820820820820 0x8e38e38a28a1861 9 pricesExtra12bcc6742b59 wordsExtra12bcc6742b59 = true := by decide +kernel
def child12bcc6742b59B := rootsExtra12bcc6742b59.flatMap (kidsLB 57797729600 0xffffffffffffffff 0x820820820820820 8)
def child12bcc6742b59U := rootsExtra12bcc6742b59.flatMap (kidsLU 57797729600 0xffffffffffffffff 0x820820820820820 8)
end PEqualNP.Outside.V_meta_124687__k15
