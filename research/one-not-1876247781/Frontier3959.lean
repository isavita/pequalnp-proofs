import GridFrontier
import TransferPrices3
import TransferPrices4
import TransferPrices1
import ShortPrices11
import TransferPrices0

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[2496, 159744, 266304, 1065216, 8521728], 10385856, 8, 1⟩
private def price1 : Voucher := ⟨[640, 2097664, 2621440], 2622080, 5, 0⟩
private def price2 : Voucher := ⟨[208896, 855638016, 1090785280, 17452564480, 34905128960, 54760833024], 55630049280, 8, 1⟩
private def price3 : Voucher := ⟨[94208, 385875968, 1090785280, 4363141120, 17452564480, 24696061952], 25088061440, 8, 1⟩
private def price4 : Voucher := ⟨[2432, 155648, 1065216, 8521728, 9961472], 10119552, 6, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons byTransportc6447cd0cc9e (ball_cons byTransporte8170bcffd0d (ball_cons byTransport32e7074d3cc1 (ball_cons shortPrice32999ae6abf4 (ball_cons byTransport05780d337799 (ball_nil)))))

def pending3959 : List ℕ := [1, 4, 13, 16, 19, 28, 30, 31, 32, 33, 36, 40, 41, 42, 43, 51, 52, 57, 60, 64, 65, 67, 68, 70, 71, 78, 79, 84, 86, 89, 91, 99, 101, 104, 110, 120, 121, 122, 123, 126, 129, 130, 131, 132, 135, 138, 139, 140, 145, 148]
theorem frontier3959 : Necessary 3959 170 pending3959 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3959
