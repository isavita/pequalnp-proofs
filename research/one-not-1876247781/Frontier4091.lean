import GridFrontier
import TransferPrices2
import TransferPrices3
import TransferPrices0
import ShortPrices2
import ShortPrices7
import Extra5069fb0592a8
import TransferPrices4

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[23, 6029312, 385875968, 1090785281, 2181570562, 4363141124, 17452564496, 24696061952], 25088061463, 10, 1⟩
private def price1 : Voucher := ⟨[448, 1073745984, 2147491968, 4294983936, 7516192768], 7516221888, 6, 1⟩
private def price2 : Voucher := ⟨[56, 134250504, 268501008, 537002016, 939524096], 939753528, 6, 1⟩
private def price3 : Voucher := ⟨[320, 4160, 16640], 20800, 5, 0⟩
private def price4 : Voucher := ⟨[54, 3456, 8322, 16644, 66576, 133152], 224694, 7, 1⟩
private def price5 : Voucher := ⟨[3200, 13107200, 34087040, 272696320, 545392640, 838860800], 852176000, 7, 1⟩
private def price6 : Voucher := ⟨[1344, 1073745984, 4294983936, 17179935744, 22548578304], 22548665664, 6, 1⟩
private def price7 : Voucher := ⟨[19, 33562626, 268501008, 318767104], 318844947, 6, 1⟩
private def price8 : Voucher := ⟨[29, 1856, 486539264, 1090523201, 4362092804, 17448371216, 31272763912], 31625172829, 10, 1⟩
private def price9 : Voucher := ⟨[1856, 486539264, 1090523201, 4362092804, 8724185629, 17448371216, 31138512896], 31625172829, 10, 1⟩
private def price10 : Voucher := ⟨[49, 1073745921, 17179934736, 34359869472, 52613349376], 52613550129, 6, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport735cd2852eea (ball_cons byTransporta0c282690f8c (ball_cons byTransportbb06a79be3e8 (ball_cons byTransport1e00cf91b765 (ball_cons shortPricee5b1486fa7f7 (ball_cons shortPrice13f471658ebf (ball_cons byTransportd8d8f9780dae (ball_cons refuteExtra5069fb0592a8 (ball_cons byTransport6f0e485d3bdd (ball_cons byTransport7750de14e9ff (ball_cons byTransporteff8748e9a27 (ball_nil)))))))))))

def pending4091 : List ℕ := [0, 3, 4, 6, 7, 9, 10, 14, 18, 19, 20, 24, 25, 26, 31, 36, 40, 43, 46, 49, 65, 71, 73, 77, 81, 82, 84, 85, 89, 93, 94, 95, 99, 100, 101, 105, 106, 111, 112, 113, 117, 119, 120, 124, 128, 132, 133, 134, 138, 142, 146, 150, 154, 155, 156, 160, 165, 170, 171, 174, 175, 178, 179, 181, 182, 184, 187, 188, 189, 190, 193, 194, 196, 199, 200, 201, 202, 205, 208, 209, 210, 211, 215, 220]
theorem frontier4091 : Necessary 4091 245 pending4091 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4091
