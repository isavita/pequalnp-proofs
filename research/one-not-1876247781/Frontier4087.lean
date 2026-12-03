import GridFrontier
import TransferPrices1
import TransferPrices3
import TransferPrices2
import CheapCheck18
import TransferPrices0
import ShapeCases0
import Extraf6e714945d2d
import Extrac095d03e71ec

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[49, 200704, 1074008065, 17184129040, 34368258080, 52613349376], 52626395185, 7, 1⟩
private def price1 : Voucher := ⟨[320, 262208, 1048832], 1311040, 6, 0⟩
private def price2 : Voucher := ⟨[200704, 822083584, 1090785280, 17452564480, 34905128960, 52613349376], 53448478720, 7, 1⟩
private def price3 : Voucher := ⟨[1920, 7864320, 34078848, 68157696, 136315392, 503316480], 511182720, 8, 1⟩
private def price4 : Voucher := ⟨[22, 1408, 524418, 4195344, 5767168], 5768598, 6, 1⟩
private def price5 : Voucher := ⟨[2432, 155648, 1065216, 8521728, 9961472], 10119552, 6, 1⟩
private def price6 : Voucher := ⟨[3712, 34078848, 272630784, 545261568, 973078528], 988286592, 7, 1⟩
private def price7 : Voucher := ⟨[50, 3200, 34078850, 272630800, 838860800], 851971250, 9, 1⟩
private def price8 : Voucher := ⟨[61, 249856, 1074008065, 4296032260, 17184129040, 34368258080, 65498251264], 65514491965, 10, 1⟩
private def price9 : Voucher := ⟨[1472, 34078848, 68157696, 272630784, 385875968], 391906752, 7, 1⟩
private def price10 : Voucher := ⟨[12288, 266240, 532480], 798720, 5, 0⟩
private def price11 : Voucher := ⟨[208896, 855638016, 1090785280, 17452564480, 34905128960, 54760833024], 55630049280, 8, 1⟩
private def price12 : Voucher := ⟨[448, 28672, 266304, 532608, 1835008], 1864128, 6, 1⟩
private def price13 : Voucher := ⟨[3136, 200704, 1074008128, 17184130048, 34368260096, 52613349376], 52626398272, 7, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport56e7525248b4 (ball_cons byTransportbc3c6a1bfd45 (ball_cons byTransporta51e630c530b (ball_cons cheap18 (ball_cons byTransport00a8e6af31ca (ball_cons byTransport05780d337799 (ball_cons byTransport6a0c78704a29 (ball_cons (by intro h; exact floor2039 (build_subset h (by decide +kernel))) (ball_cons refuteExtraf6e714945d2d (ball_cons refuteExtrac095d03e71ec (ball_cons byTransport2a3d10f057e3 (ball_cons byTransport32e7074d3cc1 (ball_cons byTransport5e29c6ae00a3 (ball_cons byTransportb40fb018e87c (ball_nil))))))))))))))

def pending4087 : List ℕ := [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 26, 27, 28, 32, 33, 34, 38, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 59, 60, 61, 62, 65, 67, 69, 73, 74, 75, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 105, 106, 107, 108, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 136, 140, 141, 142, 146, 150, 151, 154, 155, 156, 157, 159, 160, 161, 162, 163, 166, 167, 168, 169, 172, 173, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232]
theorem frontier4087 : Necessary 4087 255 pending4087 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4087
