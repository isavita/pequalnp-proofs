import GridChildPrices
import Extraa2bce6e3cd55
import Extra194a18f8740a
import Extra270a7076102b
import Extra2643f912a2c9
import TransferPrices2
import Extraf47917369192
import Extraf23cd0e410db
import Extra0531fc8a978f
import Extrab22853755a13
import Extraed8ef13c233d
import Extra056471af9b4f
import Extra9c234bede405
import Extrae09784f75640
import Extra5d91cdb80377
import Extra86b74374e717
import Extra76b99d218c3e
import Extrade628fd2d91a
import Extra56b3a6ace79e

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def chosen4023_0 : Voucher := ⟨[94208, 6029312, 385875968, 2181570560, 4363141120, 17452564480, 24696061952], 25088061440, 9, 1⟩
private def chosen4023_1 : Voucher := ⟨[59, 3776, 241664, 34087042, 136348168, 272696336, 545392672, 989855744], 1005567739, 11, 1⟩
private def chosen4023_2 : Voucher := ⟨[23, 1472, 94208, 2148016258, 4296032516, 17184130064, 17185965072, 24696061952], 24702186967, 10, 1⟩
private def chosen4023_3 : Voucher := ⟨[1984, 8126464, 520093696, 2181562496, 4363124992, 8726249984, 17452499968, 33285996544], 33814218688, 10, 1⟩
private def chosen4023_4 : Voucher := ⟨[118784, 7602176, 486539264, 4363141120, 8726282240, 17452564480, 31138512896], 31632773120, 9, 1⟩
private def chosen4023_5 : Voucher := ⟨[3, 130, 192], 195, 6, 0⟩
private def chosen4023_6 : Voucher := ⟨[520093696, 2181562496, 4363124992, 8726249984, 17452499968, 17452500928, 33285996544], 33814218688, 10, 1⟩
private def chosen4023_7 : Voucher := ⟨[31, 1984, 126976, 532610, 1065220, 4260880, 6391320], 8255455, 10, 1⟩
private def chosen4023_8 : Voucher := ⟨[31, 1984, 532610, 1065220, 2224648, 4260880], 8255455, 10, 1⟩
private def chosen4023_9 : Voucher := ⟨[23, 1472, 34078850, 272630800, 340788500, 385875968], 391906775, 9, 1⟩
private def chosen4023_10 : Voucher := ⟨[23, 1472, 34087042, 68174084, 272696336, 272725008, 385875968], 392000983, 10, 1⟩
private def chosen4023_11 : Voucher := ⟨[1856, 118784, 68174109, 136348168, 272696336, 486539264], 494262109, 10, 1⟩
private def chosen4023_12 : Voucher := ⟨[51, 3264, 34078850, 272630800, 817892400, 855638016], 869010675, 9, 1⟩
private def chosen4023_13 : Voucher := ⟨[94208, 6029312, 385875968, 4363141120, 17452564480, 19634135040, 24696061952], 25088061440, 9, 1⟩
private def chosen4023_14 : Voucher := ⟨[51, 208896, 2181570562, 17452564496, 35223896096, 54760833024], 55630049331, 10, 1⟩
private def chosen4023_15 : Voucher := ⟨[208896, 855638016, 2181570562, 17452564496, 34905129011, 54760833024], 55630049331, 10, 1⟩
private def chosen4023_16 : Voucher := ⟨[3264, 855638016, 2181771392, 17452565504, 34905131008, 54760833024], 55630052544, 10, 1⟩
private def chosen4023_17 : Voucher := ⟨[3392, 217088, 5185224960, 17452565504, 34905131008, 56908316672], 57811623232, 10, 1⟩
private def completePrices4023 : List Voucher := [chosen4023_0, chosen4023_1, chosen4023_2, chosen4023_3, chosen4023_4, chosen4023_5, chosen4023_6, chosen4023_7, chosen4023_8, chosen4023_9, chosen4023_10, chosen4023_11, chosen4023_12, chosen4023_13, chosen4023_14, chosen4023_15, chosen4023_16, chosen4023_17]
private theorem prices_correct : ∀ v ∈ completePrices4023, v.correct := by
  exact ball_cons refuteExtraa2bce6e3cd55 (ball_cons refuteExtra194a18f8740a (ball_cons refuteExtra270a7076102b (ball_cons refuteExtra2643f912a2c9 (ball_cons byTransport8af67dbf6521 (ball_cons refuteExtraf47917369192 (ball_cons refuteExtraf23cd0e410db (ball_cons refuteExtra0531fc8a978f (ball_cons refuteExtrab22853755a13 (ball_cons refuteExtraed8ef13c233d (ball_cons refuteExtra056471af9b4f (ball_cons refuteExtra9c234bede405 (ball_cons refuteExtrae09784f75640 (ball_cons refuteExtra5d91cdb80377 (ball_cons refuteExtra86b74374e717 (ball_cons refuteExtra76b99d218c3e (ball_cons refuteExtrade628fd2d91a (ball_cons refuteExtra56b3a6ace79e (ball_nil))))))))))))))))))
private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 4023)).all
    (fun s => completePrices4023.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 4023)).all
    (fun s => completePrices4023.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root4023 : RootImpossible 14 4023 := by
  apply priced_children (d := 11) completePrices4023 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 4023)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 4023)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root4023
