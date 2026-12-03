import GridFrontier
import TransferPrices3
import ShortPrices14
import TransferPrices0
import ShortPrices15

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[3200, 13107200, 838860800, 2181562496, 17452499968], 54539062400, 8, 1⟩
private def price1 : Voucher := ⟨[53, 3392, 217088, 1073745985, 4294983940, 17179935760], 56908537205, 8, 1⟩
private def price2 : Voucher := ⟨[20480, 1073745920, 4294983680], 5368729600, 6, 0⟩
private def price3 : Voucher := ⟨[57, 233472, 956301312, 1090523137, 8724185096, 17448370192], 62159818809, 8, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransportae4a93f55169 (ball_cons shortPricef7401e8ccd50 (ball_cons byTransport0d3693a70633 (ball_cons shortPriced8600af9f4de (ball_nil))))

def pending2015 : List ℕ := [1, 7, 10, 13, 18, 27, 29, 32, 33, 35, 36, 37, 44, 45, 49, 50, 54, 56, 59, 65, 67, 73, 79, 80, 83, 84, 88, 91, 97, 98, 100, 101, 105, 108, 111, 114, 115, 117, 126, 128, 131, 134, 135, 136, 141, 144]
theorem frontier2015 : Necessary 2015 166 pending2015 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier2015
