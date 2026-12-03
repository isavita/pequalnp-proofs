import GridFrontier
import TransferPrices2
import TransferPrices3
import TransferPrices0
import TransferPrices1
import LocalFloor5
import SampledCofactors

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[23, 4161, 8322, 16644, 66576, 94208], 95703, 8, 1⟩
private def price1 : Voucher := ⟨[50, 13107200, 34078850, 272630800, 545261600, 838860800], 851971250, 8, 1⟩
private def price2 : Voucher := ⟨[28672, 266304, 532608, 1065216, 1835008], 1864128, 6, 1⟩
private def price3 : Voucher := ⟨[4160, 16640, 20480], 20800, 5, 0⟩
private def price4 : Voucher := ⟨[225280, 14417920, 922746880, 1090785280, 2181570560, 4363141120, 34905128960, 59055800320], 59993190400, 10, 1⟩
private def price5 : Voucher := ⟨[23, 94208, 6029312, 17043521, 68174084, 272696336, 386408578], 392000983, 10, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransport96c429a346be (ball_cons byTransportdb2b2b6fd3ec (ball_cons byTransport151cd0eb8a22 (ball_cons byTransport65e5c7ed171a (ball_cons cert_f5 (ball_cons sampledCofactorf6d52f6e4904 (ball_nil))))))

def pending4093 : List ℕ := [0, 3, 6, 9, 14, 15, 20, 21, 24, 28, 29, 34, 38, 63, 69, 71, 75, 87, 101, 107, 109, 120, 128, 148, 158, 164, 174, 179, 188, 193, 196, 199, 200, 201, 202, 209, 215, 220]
theorem frontier4093 : Necessary 4093 245 pending4093 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4093
