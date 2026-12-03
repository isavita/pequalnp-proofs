import GridFrontier
import TransferPrices0
import ShortPrices4
import TransferPrices3
import TransferPrices1
import ShortPrices7
import Extra3f3f5d2edeb3
import Extraa2bce6e3cd55
import TransferPrices2
import ShortPrices3
import ShortPrices6
import ShortPrices10
import ShortPrices11

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[3200, 8322, 66576, 133152, 204800], 208050, 6, 1⟩
private def price1 : Voucher := ⟨[1408, 5767168, 34078850, 68157700, 272630800, 369098752], 374867350, 7, 1⟩
private def price2 : Voucher := ⟨[1073741825, 4294967300, 5368709120], 5368709125, 5, 0⟩
private def price3 : Voucher := ⟨[3136, 4161, 66576, 133152, 200704], 203889, 6, 1⟩
private def price4 : Voucher := ⟨[3328, 16644, 66576, 133152, 212992], 216372, 6, 1⟩
private def price5 : Voucher := ⟨[1856, 4161, 16644, 66576, 118784], 120669, 7, 1⟩
private def price6 : Voucher := ⟨[217088, 1073745921, 4294983684, 34359869472, 56908316672], 56908533813, 8, 1⟩
private def price7 : Voucher := ⟨[3200, 13107200, 34078850, 272630800, 545261600, 838860800], 851971250, 7, 1⟩
private def price8 : Voucher := ⟨[57, 3648, 134218248, 268436496, 536872992, 956301312], 956305017, 7, 1⟩
private def price9 : Voucher := ⟨[94208, 6029312, 385875968, 2181570560, 4363141120, 17452564480, 24696061952], 25088061440, 9, 1⟩
private def price10 : Voucher := ⟨[20480, 1073745920, 4294983680], 5368729600, 6, 0⟩
private def price11 : Voucher := ⟨[29, 118784, 16781313, 134250504, 268501008, 486539264], 486658077, 7, 1⟩
private def price12 : Voucher := ⟨[1408, 90112, 33562754, 67125508, 268502032, 369098752], 369190294, 7, 1⟩
private def price13 : Voucher := ⟨[1920, 7864320, 34078850, 68157700, 272630800, 503316480], 511182750, 8, 1⟩
private def price14 : Voucher := ⟨[94208, 1073745921, 4294983684, 17179934736, 24696061952], 24696156183, 7, 1⟩
private def price15 : Voucher := ⟨[118784, 1073745921, 4294983684, 17179934736, 31138512896], 31138631709, 7, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13, price14, price15]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport1fba8fd6cb89 (ball_cons shortPricee2b6afe7d1a8 (ball_cons byTransportda136acf44d8 (ball_cons byTransport5fcf96b167c0 (ball_cons byTransport49664780fb14 (ball_cons byTransport5afe1cc195ad (ball_cons byTransport6436a6a0f881 (ball_cons shortPrice813876221763 (ball_cons refuteExtra3f3f5d2edeb3 (ball_cons refuteExtraa2bce6e3cd55 (ball_cons byTransport0d3693a70633 (ball_cons byTransport699887c11dd0 (ball_cons shortPricedef1897dde79 (ball_cons shortPricee1c63d77b37c (ball_cons shortPrice36822a345644 (ball_cons shortPrice9a4910f799e7 (ball_nil))))))))))))))))

def pending4094 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 55, 56, 57, 58, 61, 62, 63, 67, 68, 69, 73, 74, 77, 79, 80, 82, 83, 87, 88, 89, 93, 94, 95, 99, 100, 101, 105, 106, 107, 111, 113, 114, 117, 118, 119, 121, 122, 126, 127, 128, 132, 136, 137, 138, 142, 146, 147, 148, 149, 152, 153, 154, 155, 158, 159, 160, 164, 165, 166, 170, 174, 175, 176, 180, 181, 182, 183, 186, 188, 189, 191, 192, 194, 195, 197, 198, 199, 200, 201, 203, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 230, 231, 232]
theorem frontier4094 : Necessary 4094 255 pending4094 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4094
