import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtrac67053cc993d : List ℕ := [31, 1984, 520093696, 1090523201, 4362092804, 8724185608, 17448371216, 33285996544]
def pricesExtrac67053cc993d : List (ℕ × ℕ) := [(318844947, 7), (7516221888, 7), (25082032128, 8), (95703, 8), (24696156183, 8), (16106189775, 9), (16357848000, 9), (20719940800, 8), (453097179, 9), (25082033623, 10)]
private theorem subc67053cc993d_0 : localRefute wiresExtrac67053cc993d 318844947 6 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_1 : localRefute wiresExtrac67053cc993d 7516221888 6 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_2 : localRefute wiresExtrac67053cc993d 25082032128 7 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_3 : localRefute wiresExtrac67053cc993d 95703 7 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_4 : localRefute wiresExtrac67053cc993d 24696156183 7 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_5 : localRefute wiresExtrac67053cc993d 16106189775 8 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_6 : localRefute wiresExtrac67053cc993d 16357848000 8 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_7 : localRefute wiresExtrac67053cc993d 20719940800 7 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_8 : localRefute wiresExtrac67053cc993d 453097179 8 1 := verifiedCut (by decide +kernel)
private theorem subc67053cc993d_9 : localRefute wiresExtrac67053cc993d 25082033623 9 1 := verifiedCut (by decide +kernel)
theorem validExtrac67053cc993d : ∀ p ∈ pricesExtrac67053cc993d, localRefute wiresExtrac67053cc993d p.1 (p.2-1) 1 := ball_cons subc67053cc993d_0 (ball_cons subc67053cc993d_1 (ball_cons subc67053cc993d_2 (ball_cons subc67053cc993d_3 (ball_cons subc67053cc993d_4 (ball_cons subc67053cc993d_5 (ball_cons subc67053cc993d_6 (ball_cons subc67053cc993d_7 (ball_cons subc67053cc993d_8 (ball_cons subc67053cc993d_9 (ball_nil))))))))))
def wordsExtrac67053cc993d := inputWords wiresExtrac67053cc993d 33806219231 1325483205 pricesExtrac67053cc993d
def rootsExtrac67053cc993d := initialStates wordsExtrac67053cc993d 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8628e28a38e3924 11
theorem settingsExtrac67053cc993d : checkInputs wiresExtrac67053cc993d 33806219231 1325483205 32480736026 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8628e28a38e3924 11 pricesExtrac67053cc993d wordsExtrac67053cc993d = true := by decide +kernel
def childc67053cc993dB := rootsExtrac67053cc993d.flatMap (kidsLB 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
def childc67053cc993dU := rootsExtrac67053cc993d.flatMap (kidsLU 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
end PEqualNP.Outside.V_meta_124687__k15
