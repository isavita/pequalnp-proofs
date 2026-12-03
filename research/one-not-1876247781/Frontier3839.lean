import GridFrontier
import TransferPrices2
import TransferPrices0
import TransferPrices3
import TransferPrices1
import Extra94bfc6b0adab

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[22, 1408, 90112, 33562754, 268502032, 369098752], 369190294, 8, 1⟩
private def price1 : Voucher := ⟨[23, 1472, 4161, 8322, 66576, 94208], 95703, 8, 1⟩
private def price2 : Voucher := ⟨[22, 1408, 5767168, 34078850, 272630800, 369098752], 374867350, 8, 1⟩
private def price3 : Voucher := ⟨[12, 520, 768], 780, 5, 0⟩
private def price4 : Voucher := ⟨[448, 28672, 266304, 532608, 1835008], 1864128, 6, 1⟩
private def price5 : Voucher := ⟨[29, 118784, 16781313, 134250504, 268501008, 486539264], 486658077, 7, 1⟩
private def price6 : Voucher := ⟨[29, 118784, 486539264, 1090523201, 4362092804, 8724185608, 17448371216, 31138512896], 31625172829, 10, 1⟩
private def price7 : Voucher := ⟨[7, 448, 4161, 8322, 28672], 29127, 6, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport84ad6e9c020d (ball_cons byTransport13a4be9b5af2 (ball_cons byTransport1786b0da47a9 (ball_cons byTransportcd970e5f07e7 (ball_cons byTransport5e29c6ae00a3 (ball_cons byTransport699887c11dd0 (ball_cons refuteExtra94bfc6b0adab (ball_cons byTransport021d4a2284d3 (ball_nil))))))))

def pending3839 : List ℕ := [0, 1, 2, 3, 6, 9, 12, 17, 18, 23, 24, 31, 35, 36, 39, 42, 45, 48, 57, 61, 62, 67, 68, 71, 72, 90, 98, 100, 116, 122, 130, 132, 136, 145, 151, 153, 157, 163, 167, 177, 179, 183, 189, 191, 195, 200, 206, 211, 214, 215, 216, 217, 221, 226]
theorem frontier3839 : Necessary 3839 251 pending3839 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3839
