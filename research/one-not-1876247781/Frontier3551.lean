import GridFrontier
import ShortPrices11
import TransferPrices0
import ShortPrices12
import ShortPrices15
import TransferPrices1

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[1728, 110592, 452984832, 1090523200, 2181046400, 17448371200], 29444126400, 8, 1⟩
private def price1 : Voucher := ⟨[20480, 1073745920, 4294983680], 5368729600, 6, 0⟩
private def price2 : Voucher := ⟨[29, 118784, 486539264, 1090523137, 4362092548, 17448370192], 31625170973, 8, 1⟩
private def price3 : Voucher := ⟨[233472, 14942208, 956301312, 1090785280, 17452564480, 34905128960], 62174760960, 8, 1⟩
private def price4 : Voucher := ⟨[1536, 268436480, 402653184], 402654720, 6, 0⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons shortPrice3b2d5864c86e (ball_cons byTransport0d3693a70633 (ball_cons shortPrice1ea6b1dd4951 (ball_cons shortPrice92dcb582934d (ball_cons byTransport667ad5fb02d5 (ball_nil)))))

def pending3551 : List ℕ := [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 18, 23, 24, 25, 26, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 45, 46, 47, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 93, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142]
theorem frontier3551 : Necessary 3551 163 pending3551 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3551
