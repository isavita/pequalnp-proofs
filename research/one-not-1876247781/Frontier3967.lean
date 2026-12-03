import GridFrontier
import TransferPrices0
import ShortPrices6
import Extra2ae6b7682fce
import ShortPrices1
import TransferPrices4
import SamplePrices25a610d97b
import PricedCases1
import Extra11a75fda5f3c
import TransferPrices1
import ShortPrices3
import ShortPrices12

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[2432, 155648, 1065216, 8521728, 9961472], 10119552, 6, 1⟩
private def price1 : Voucher := ⟨[50, 3200, 204800, 268502032, 537004064, 838860800], 839068850, 7, 1⟩
private def price2 : Voucher := ⟨[6, 260, 384], 390, 6, 0⟩
private def price3 : Voucher := ⟨[23, 1472, 4161, 16644, 66576, 94208], 95703, 7, 1⟩
private def price4 : Voucher := ⟨[1408, 90112, 369098752, 4362092800, 17448371200], 23991510400, 7, 1⟩
private def price5 : Voucher := ⟨[38, 2432, 16644, 133152, 155648], 158118, 6, 1⟩
private def price6 : Voucher := ⟨[448, 28672, 1090523200, 2181046400, 4362092800, 7516192768], 7633662400, 7, 1⟩
private def price7 : Voucher := ⟨[204800, 13107200, 272696320, 545392640, 838860800], 852176000, 9, 1⟩
private def price8 : Voucher := ⟨[20, 1040, 1280], 1300, 6, 0⟩
private def price9 : Voucher := ⟨[208896, 855638016, 1090785280, 17452564480, 34905128960, 54760833024], 55630049280, 8, 1⟩
private def price10 : Voucher := ⟨[3200, 13107200, 838860800, 17452499968, 34904999936], 54539062400, 7, 1⟩
private def price11 : Voucher := ⟨[23, 1472, 94208, 266305, 1065220, 4260880], 6125015, 8, 1⟩
private def price12 : Voucher := ⟨[39, 2496, 159744, 1073745985, 4294983940, 34359871520], 41876093415, 8, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport05780d337799 (ball_cons shortPrice6dc069b6b7c3 (ball_cons refuteExtra2ae6b7682fce (ball_cons shortPriceddce5dd455ab (ball_cons byTransport2f80f9b5ac27 (ball_cons byTransporte0efff6eb408 (ball_cons samplePrice4cd025b30d00 (ball_cons (by intro h; exact floor3965 (build_subset h (by decide +kernel))) (ball_cons refuteExtra11a75fda5f3c (ball_cons byTransport32e7074d3cc1 (ball_cons byTransport5c4b44364a37 (ball_cons shortPrice696532a62012 (ball_cons shortPriceff608ad4d62e (ball_nil)))))))))))))

def pending3967 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 21, 22, 25, 26, 27, 31, 32, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 59, 60, 62, 65, 66, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 94, 95, 98, 99, 100, 101, 104, 105, 108, 109, 110, 111, 112, 113, 115, 116, 120, 124, 128, 129, 130, 134, 138, 140, 141, 145, 146, 147, 151, 152, 153, 154, 157, 158, 159, 163, 167, 168, 169, 173, 177, 178, 179, 183, 184, 185, 189, 190, 191, 195, 196, 197, 199, 200, 202, 203, 205, 206, 208, 209, 210, 211, 212, 214, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 227, 228]
theorem frontier3967 : Necessary 3967 251 pending3967 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3967
