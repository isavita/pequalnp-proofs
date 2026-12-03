import GridFrontier
import Extra477e4d4c20c4
import Extrac8afe6f1a8cd
import Extra35c32d8e50b4
import Extrac6314ebdbc59
import Extraf6e714945d2d
import TransferPrices1
import Extrad6bcc2a77ca9
import Extradc431656f214
import Extra493610910691

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def price0 : Voucher := ⟨[62, 3968, 253952, 532610, 1065220, 4260880, 8521760], 16510910, 10, 1⟩
private def price1 : Voucher := ⟨[1856, 118784, 486539264, 1090785344, 4363141376, 17452565504, 31138512896], 31632774976, 10, 1⟩
private def price2 : Voucher := ⟨[3776, 241664, 1074008128, 2148016256, 17184130048, 34368260096, 63350767616], 63366479552, 10, 1⟩
private def price3 : Voucher := ⟨[3008, 192512, 1074008128, 2148016256, 4296032512, 34368260096, 50465865728], 50478382016, 10, 1⟩
private def price4 : Voucher := ⟨[61, 249856, 1074008065, 4296032260, 17184129040, 34368258080, 65498251264], 65514491965, 10, 1⟩
private def price5 : Voucher := ⟨[1536, 268436480, 402653184], 402654720, 6, 0⟩
private def price6 : Voucher := ⟨[1984, 126976, 17043520, 34087040, 68174080, 272696320, 520220672], 528349120, 10, 1⟩
private def price7 : Voucher := ⟨[31, 126976, 128960, 266305, 532610, 1065220, 4260880], 8255455, 10, 1⟩
private def price8 : Voucher := ⟨[3712, 237568, 34087040, 272696320, 545499136, 973078528], 988524160, 9, 1⟩
private def prices : List Voucher := [price0, price1, price2, price3, price4, price5, price6, price7, price8]
private lemma sound : ∀ v ∈ prices, v.correct := by
  exact ball_cons refuteExtra477e4d4c20c4 (ball_cons refuteExtrac8afe6f1a8cd (ball_cons refuteExtra35c32d8e50b4 (ball_cons refuteExtrac6314ebdbc59 (ball_cons refuteExtraf6e714945d2d (ball_cons byTransport667ad5fb02d5 (ball_cons refuteExtrad6bcc2a77ca9 (ball_cons refuteExtradc431656f214 (ball_cons refuteExtra493610910691 (ball_nil)))))))))

def pending3575 : List ℕ := [4, 16, 57, 61, 64, 65, 81, 89, 96, 104]
theorem frontier3575 : Necessary 3575 167 pending3575 :=
  necessary_of_prices prices sound (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.frontier3575
