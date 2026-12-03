import GridFrontier
import TransferPrices0
import ShortPrices7
import Extracb8e8b1da911
import TransferPrices1
import TransferPrices2
import ShortPrices2
import TransferPrices4
import Extrabda0fe28c18f
import TransferPrices3
import ShortPrices8
import ShortPrices13
import ShortPrices14

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[50, 3200, 524418, 4195344, 13107200], 13110450, 6, 1⟩
private def price1 : Voucher := ⟨[3392, 217088, 16781376, 67125504, 268502016, 889192448], 889412928, 7, 1⟩
private def price2 : Voucher := ⟨[40, 520, 2560], 2600, 5, 0⟩
private def price3 : Voucher := ⟨[50, 3200, 8322, 66576, 204800], 208050, 6, 1⟩
private def price4 : Voucher := ⟨[3200, 13107200, 838860800, 2181562496, 17452499968], 54539062400, 7, 1⟩
private def price5 : Voucher := ⟨[50, 3200, 33554562, 268436496, 838860800], 838864050, 6, 1⟩
private def price6 : Voucher := ⟨[53, 3392, 4161, 16644, 66576, 217088], 220533, 7, 1⟩
private def price7 : Voucher := ⟨[2240, 143360, 1073745985, 2147491970, 37580963840], 37581109475, 7, 1⟩
private def price8 : Voucher := ⟨[155648, 532608, 1065216, 9961472], 10119552, 6, 1⟩
private def price9 : Voucher := ⟨[22, 1408, 5767168, 34078850, 272630800, 369098752], 374867350, 8, 1⟩
private def price10 : Voucher := ⟨[49, 200704, 1074008065, 17184129040, 34368258080, 52613349376], 52626395185, 7, 1⟩
private def price11 : Voucher := ⟨[1536, 268436480, 402653184], 402654720, 6, 0⟩
private def price12 : Voucher := ⟨[2240, 143360, 1074008128, 2148016256, 37580963840], 37590284480, 7, 1⟩
private def price13 : Voucher := ⟨[56, 14680064, 136347656, 272695312, 939524096], 954433592, 8, 1⟩
private def price14 : Voucher := ⟨[38, 2432, 155648, 33562754, 67125508, 537004064], 637692326, 7, 1⟩
private def price15 : Voucher := ⟨[3456, 221184, 33562752, 67125504, 268502016, 905969664], 906194304, 7, 1⟩
private def price16 : Voucher := ⟨[2496, 10223616, 1074008128, 2148016256, 4296032512, 41875931136], 41886316992, 8, 1⟩
private def price17 : Voucher := ⟨[53, 3392, 217088, 1073745985, 4294983940, 17179935760], 56908537205, 8, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13, price14, price15, price16, price17]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport2693937c85f1 (ball_cons shortPrice352d07ec2092 (ball_cons refuteExtracb8e8b1da911 (ball_cons byTransport651c97418622 (ball_cons byTransport785886d616bf (ball_cons byTransport8610c5207134 (ball_cons shortPriceac5633066b73 (ball_cons byTransportfca573eeec55 (ball_cons refuteExtrabda0fe28c18f (ball_cons byTransport1786b0da47a9 (ball_cons byTransport56e7525248b4 (ball_cons byTransport667ad5fb02d5 (ball_cons byTransportaddc74ae5239 (ball_cons byTransportea104ff7e9e2 (ball_cons byTransportfdcbb15dfd0a (ball_cons shortPrice7911206c1fe4 (ball_cons shortPricea943cb1183db (ball_cons shortPricef7401e8ccd50 (ball_nil))))))))))))))))))

def pending2047 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 23, 27, 28, 29, 30, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 57, 58, 61, 62, 63, 64, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 81, 82, 86, 87, 88, 92, 93, 94, 95, 100, 104, 105, 106, 110, 111, 112, 113, 115, 116, 120, 121, 122, 126, 130, 131, 132, 136, 140, 141, 142, 143, 144, 145, 149, 150, 151, 155, 156, 157, 161, 162, 163, 167, 168, 169, 173, 174, 177, 181, 182, 183, 187, 188, 189, 193, 194, 195, 197, 199, 200, 201, 202, 203, 204, 205, 206, 207, 209, 210, 212, 213, 214, 215, 216, 217, 218, 219, 221, 222, 223, 224, 225, 227, 228, 229, 230, 231, 232]
theorem frontier2047 : Necessary 2047 255 pending2047 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier2047
