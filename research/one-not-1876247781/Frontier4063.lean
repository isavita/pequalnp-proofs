import GridFrontier
import ShortPrices9
import TransferPrices0
import ShortPrices10
import FinalCases4
import Extra589de64d1dd9
import TransferPrices2
import ShortPrices11
import ShortPrices13
import SamplePrices4f6b0be349
import LocalFloor5
import CheapCheck18
import TransferPrices1
import ShortPrices12
import ShortPrices14

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[21, 1344, 86016, 1073745985, 4294983940, 17179935760], 22548665685, 7, 1⟩
private def price1 : Voucher := ⟨[20480, 1073745920, 4294983680], 5368729600, 6, 0⟩
private def price2 : Voucher := ⟨[1344, 86016, 352321536, 1090523200, 4362092800, 17448371200], 22900987200, 7, 1⟩
private def price3 : Voucher := ⟨[1472, 94208, 385875968, 1090523200, 4362092800, 17448371200], 25082033600, 10, 1⟩
private def price4 : Voucher := ⟨[13369344, 855638016, 2181562368, 17452498944, 34904997888, 54760833024], 55629840384, 7, 1⟩
private def price5 : Voucher := ⟨[3200, 13107200, 838860800, 2181562496, 17452499968], 54539062400, 7, 1⟩
private def price6 : Voucher := ⟨[1728, 110592, 452984832, 1090523200, 2181046400, 17448371200], 29444126400, 8, 1⟩
private def price7 : Voucher := ⟨[51, 3264, 208896, 1073745985, 2147491970, 17179935760], 54761045235, 8, 1⟩
private def price8 : Voucher := ⟨[28, 7340032, 469762048, 8726249480, 17452498960], 30541873180, 7, 1⟩
private def price9 : Voucher := ⟨[225280, 14417920, 922746880, 1090785280, 2181570560, 4363141120, 34905128960, 59055800320], 59993190400, 10, 1⟩
private def price10 : Voucher := ⟨[1920, 7864320, 34078848, 68157696, 136315392, 503316480], 511182720, 8, 1⟩
private def price11 : Voucher := ⟨[320, 4160, 16640], 20800, 6, 0⟩
private def price12 : Voucher := ⟨[3200, 13107200, 838860800, 17452499968, 34904999936], 54539062400, 7, 1⟩
private def price13 : Voucher := ⟨[23, 94208, 385875968, 1090523137, 4362092548, 17448370192], 25082032151, 8, 1⟩
private def price14 : Voucher := ⟨[29, 118784, 486539264, 1090523137, 4362092548, 17448370192], 31625170973, 8, 1⟩
private def price15 : Voucher := ⟨[39, 2496, 159744, 1073745985, 4294983940, 34359871520], 41876093415, 8, 1⟩
private def price16 : Voucher := ⟨[229376, 14680064, 939524096, 8726282240, 17452564480], 61083975680, 7, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13, price14, price15, price16]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons shortPrice43fa3477f930 (ball_cons byTransport0d3693a70633 (ball_cons shortPricec949dfb96014 (ball_cons (by intro h; exact shapeBound4 (build_subset h (by decide +kernel))) (ball_cons refuteExtra589de64d1dd9 (ball_cons byTransport785886d616bf (ball_cons shortPrice3b2d5864c86e (ball_cons shortPricec80228952b89 (ball_cons samplePricede3ea41b4087 (ball_cons cert_f5 (ball_cons cheap18 (ball_cons byTransport29fdcd2b9270 (ball_cons byTransport5c4b44364a37 (ball_cons shortPrice1f563ce94a79 (ball_cons shortPrice1ea6b1dd4951 (ball_cons shortPriceff608ad4d62e (ball_cons shortPrice8cf7c3422397 (ball_nil)))))))))))))))))

def pending4063 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 26, 27, 30, 31, 32, 36, 37, 38, 39, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 117, 118, 119, 120, 121, 122, 126, 127, 128, 129, 132, 133, 134, 138, 139, 142, 143, 144, 148, 149, 152, 156, 157, 158, 159, 162, 166, 167, 168, 170, 174, 175, 176, 177, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 204, 205, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 224, 225, 226, 232]
theorem frontier4063 : Necessary 4063 249 pending4063 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier4063
