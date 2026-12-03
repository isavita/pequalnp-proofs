import GridFrontier
import TransferPrices4
import TransferPrices0
import TransferPrices2
import TransferPrices1
import TransferPrices3
import SamplePricesfbdcf36341

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[3712, 15204352, 34078848, 136315392, 272630784, 545261568], 988286592, 8, 1⟩
private def price1 : Voucher := ⟨[1920, 122880, 33562752, 67125504, 134251008, 268502016], 503441280, 8, 1⟩
private def price2 : Voucher := ⟨[3200, 204800, 13107200, 34087040, 272696320, 545392640], 852176000, 8, 1⟩
private def price3 : Voucher := ⟨[13, 53248, 1090523137, 4362092548, 8724185096, 13958643712], 14176800781, 7, 1⟩
private def price4 : Voucher := ⟨[3, 16777217, 33554434], 50331651, 5, 0⟩
private def price5 : Voucher := ⟨[77824, 4980736, 17043456, 34086912, 272695296], 323825664, 6, 1⟩
private def price6 : Voucher := ⟨[23, 1472, 94208, 1090523201, 2181046402, 4362092804, 24964563984], 25082033623, 10, 1⟩
private def price7 : Voucher := ⟨[31, 1984, 16781377, 33562754, 67236100, 134251016, 268502032], 520222687, 10, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransporte97f2396f5ca (ball_cons byTransport31e4ee780e86 (ball_cons byTransport861b98168a68 (ball_cons byTransport47c05deb665b (ball_cons byTransport1e67eb97e5c1 (ball_cons byTransportc409965f51a2 (ball_cons byTransportcca1e7a14d58 (ball_cons samplePrice591fd9b41898 (ball_nil))))))))

def pending4079 : List ℕ := [1, 14, 24, 34, 36, 40, 44, 47, 50, 55, 56, 61, 62, 63, 67, 71, 75, 79, 118, 128, 142, 148, 168, 175, 184, 189, 192, 195, 196, 198, 205, 211, 216]
theorem frontier4079 : Necessary 4079 241 pending4079 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4079
