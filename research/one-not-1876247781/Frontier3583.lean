import GridFrontier
import ShortPrices4
import ShortPrices8
import TransferPrices1
import ShortPrices5
import FinalCases4
import Extrac8afe6f1a8cd
import ShortPrices11
import Extrac6314ebdbc59
import Extra94bfc6b0adab
import ShortPrices0
import ShortPrices12

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[1856, 118784, 16781376, 67125504, 268502016, 486539264], 486659904, 7, 1⟩
private def price1 : Voucher := ⟨[3712, 15204352, 34078848, 272630784, 545261568, 973078528], 988286592, 7, 1⟩
private def price2 : Voucher := ⟨[24, 268435472, 402653184], 402653208, 5, 0⟩
private def price3 : Voucher := ⟨[1920, 122880, 33562752, 67125504, 268502016, 503316480], 503441280, 7, 1⟩
private def price4 : Voucher := ⟨[1856, 118784, 16781377, 67125508, 268502032, 486539264], 486659933, 10, 1⟩
private def price5 : Voucher := ⟨[1856, 118784, 486539264, 1090785344, 4363141376, 17452565504, 31138512896], 31632774976, 10, 1⟩
private def price6 : Voucher := ⟨[3712, 237568, 33562754, 268502032, 537004064, 973078528], 973319866, 8, 1⟩
private def price7 : Voucher := ⟨[1728, 110592, 452984832, 1090523200, 2181046400, 17448371200], 29444126400, 8, 1⟩
private def price8 : Voucher := ⟨[3008, 192512, 1074008128, 2148016256, 4296032512, 34368260096, 50465865728], 50478382016, 10, 1⟩
private def price9 : Voucher := ⟨[29, 118784, 486539264, 1090523201, 4362092804, 8724185608, 17448371216, 31138512896], 31625172829, 10, 1⟩
private def price10 : Voucher := ⟨[13, 53248, 1090523137, 4362092548, 8724185096, 13958643712], 14176800781, 7, 1⟩
private def price11 : Voucher := ⟨[20, 260, 1280], 1300, 6, 0⟩
private def price12 : Voucher := ⟨[25, 16781313, 134250504, 268501008, 419430400], 419532825, 6, 1⟩
private def price13 : Voucher := ⟨[15, 4161, 8322, 16644, 61440], 62415, 7, 1⟩
private def price14 : Voucher := ⟨[960, 4161, 8322, 16644, 61440], 62415, 7, 1⟩
private def price15 : Voucher := ⟨[1920, 7864320, 34078848, 68157696, 272630784, 503316480], 511182720, 7, 1⟩
private def price16 : Voucher := ⟨[29, 118784, 486539264, 1090523137, 4362092548, 17448370192], 31625170973, 8, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13, price14, price15, price16]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons shortPricef704d5c80375 (ball_cons shortPrice23f192155000 (ball_cons byTransport327329c7e673 (ball_cons shortPricebd583f7948fa (ball_cons (by intro h; exact floor3582 (build_subset h (by decide +kernel))) (ball_cons refuteExtrac8afe6f1a8cd (ball_cons shortPrice3ea3abec519b (ball_cons shortPrice3b2d5864c86e (ball_cons refuteExtrac6314ebdbc59 (ball_cons refuteExtra94bfc6b0adab (ball_cons byTransport47c05deb665b (ball_cons byTransport5087f85710dc (ball_cons byTransport5be981787e0d (ball_cons shortPrice78b88ff2af5e (ball_cons shortPrice601d933fabbe (ball_cons shortPrice5b1978424fff (ball_cons shortPrice1ea6b1dd4951 (ball_nil)))))))))))))))))

def pending3583 : List ℕ := [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 17, 21, 22, 23, 27, 31, 32, 33, 34, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 59, 60, 63, 64, 65, 66, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 88, 89, 90, 94, 95, 96, 97, 100, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 120, 124, 125, 126, 130, 131, 134, 135, 138, 140, 141, 142, 145, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 160, 162, 163, 164, 167, 168, 169, 170, 171, 173, 177, 178, 179, 183, 184, 185, 187, 189, 190, 191, 192, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 207, 208, 209, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 227, 228, 248]
theorem frontier3583 : Necessary 3583 251 pending3583 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3583
