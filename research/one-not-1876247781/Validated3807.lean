import GridChildPrices
import Extra3855d5253212
import Extra02e7ff747124
import Extraac4974facd03
import Extrab9970a9fd5ac
import Extra3dcb90892384
import Extra2ab10a46f00e
import Extra26e3400566ef
import Extrac7de897c456c
import Extraf31a81036d35
import Extra1a0ec2b7c5f9
import Extrad19a468185ac
import Extrada4bf4548627
import Extra2f4bb3c0131b
import Extra163936f49809
import Extra9285f2994857
import Extrac6f8404d4ae3

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def chosen3807_0 : Voucher := ⟨[1408, 90112, 369098752, 2181046400, 17448371200], 23991510400, 8, 1⟩
private def chosen3807_1 : Voucher := ⟨[29, 118784, 486539264, 1090523137, 8724185096, 17448370192], 31625170973, 9, 1⟩
private def chosen3807_2 : Voucher := ⟨[23, 1472, 94208, 1073745985, 2147491970, 17179935760], 24696157655, 9, 1⟩
private def chosen3807_3 : Voucher := ⟨[1408, 5767168, 369098752, 2181562496, 17452499968], 23997187456, 8, 1⟩
private def chosen3807_4 : Voucher := ⟨[6, 130, 384], 390, 6, 0⟩
private def chosen3807_5 : Voucher := ⟨[86016, 1073745921, 17179934736, 17179934741], 22548664341, 7, 1⟩
private def chosen3807_6 : Voucher := ⟨[86016, 1090523136, 17448370176, 17532256256], 22900985856, 7, 1⟩
private def chosen3807_7 : Voucher := ⟨[1408, 90112, 369098752, 17448371200, 19629417600], 23991510400, 8, 1⟩
private def chosen3807_8 : Voucher := ⟨[23, 1472, 94208, 1079775297, 2148016258, 17184130064], 24702186967, 10, 1⟩
private def chosen3807_9 : Voucher := ⟨[1472, 94208, 385875968, 2181046400, 17448371200, 18538894400], 25082033600, 9, 1⟩
private def chosen3807_10 : Voucher := ⟨[29, 118784, 1073745985, 8589969224, 17179935760], 31138633565, 9, 1⟩
private def chosen3807_11 : Voucher := ⟨[118784, 486539264, 1090523136, 17448370176, 26172555264], 31625170944, 8, 1⟩
private def chosen3807_12 : Voucher := ⟨[29, 1856, 118784, 1560285249, 8724185608, 17448371216], 31625172829, 10, 1⟩
private def chosen3807_13 : Voucher := ⟨[1856, 118784, 486539264, 1090523229, 8724185608, 17448371216], 31625172829, 10, 1⟩
private def chosen3807_14 : Voucher := ⟨[217088, 889192448, 1090523136, 17448370176, 52345110528], 57797726208, 8, 1⟩
private def chosen3807_15 : Voucher := ⟨[221184, 905969664, 2181046400, 17448371200, 34896743808], 58888252800, 9, 1⟩
private def completePrices3807 : List Voucher := [chosen3807_0, chosen3807_1, chosen3807_2, chosen3807_3, chosen3807_4, chosen3807_5, chosen3807_6, chosen3807_7, chosen3807_8, chosen3807_9, chosen3807_10, chosen3807_11, chosen3807_12, chosen3807_13, chosen3807_14, chosen3807_15]
private theorem prices_correct : ∀ v ∈ completePrices3807, v.correct := by
  exact ball_cons refuteExtra3855d5253212 (ball_cons refuteExtra02e7ff747124 (ball_cons refuteExtraac4974facd03 (ball_cons refuteExtrab9970a9fd5ac (ball_cons refuteExtra3dcb90892384 (ball_cons refuteExtra2ab10a46f00e (ball_cons refuteExtra26e3400566ef (ball_cons refuteExtrac7de897c456c (ball_cons refuteExtraf31a81036d35 (ball_cons refuteExtra1a0ec2b7c5f9 (ball_cons refuteExtrad19a468185ac (ball_cons refuteExtrada4bf4548627 (ball_cons refuteExtra2f4bb3c0131b (ball_cons refuteExtra163936f49809 (ball_cons refuteExtra9285f2994857 (ball_cons refuteExtrac6f8404d4ae3 (ball_nil))))))))))))))))
private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 3807)).all
    (fun s => completePrices3807.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 3807)).all
    (fun s => completePrices3807.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root3807 : RootImpossible 14 3807 := by
  apply priced_children (d := 11) completePrices3807 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 3807)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 3807)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root3807
