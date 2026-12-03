import GridChildPrices
import Extracddac6eff9ff
import Extra0fe9ede7b70e
import Extra75f168a86300
import Extra634c53caaa7c
import Extraa3d3451616c7
import Extra18ee95d5b30d
import Extraf0c60f551144
import Extrae1a7b3982a1a
import Extra3226366c9235
import Extra7ebf5264d9e0
import Extra7e265b82cbef
import Extrae53c08613fea

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def chosen3837_0 : Voucher := ⟨[7, 4161, 8322, 28672], 29127, 7, 1⟩
private def chosen3837_1 : Voucher := ⟨[28, 114688, 134251016, 268502032, 469762048], 469878556, 8, 1⟩
private def chosen3837_2 : Voucher := ⟨[28672, 266304, 532608, 1835008], 1864128, 7, 1⟩
private def chosen3837_3 : Voucher := ⟨[22, 524418, 4195344, 5767168], 5768598, 7, 1⟩
private def chosen3837_4 : Voucher := ⟨[23, 94208, 266305, 532610, 6095888], 6125015, 9, 1⟩
private def chosen3837_5 : Voucher := ⟨[23, 94208, 532610, 4260880, 6033473], 6125015, 9, 1⟩
private def chosen3837_6 : Voucher := ⟨[23, 6029312, 34078850, 272630800, 386138177], 391906775, 9, 1⟩
private def chosen3837_7 : Voucher := ⟨[6029312, 17039447, 34078850, 272630800, 385875968], 391906775, 9, 1⟩
private def chosen3837_8 : Voucher := ⟨[23, 94208, 6029312, 17043521, 272696336, 386408578], 392000983, 10, 1⟩
private def chosen3837_9 : Voucher := ⟨[23, 6029312, 17043521, 34087042, 272725008, 385875968], 392000983, 10, 1⟩
private def chosen3837_10 : Voucher := ⟨[15, 61440, 1073745985, 2147491970, 16106160648], 16106189775, 9, 1⟩
private def chosen3837_11 : Voucher := ⟨[54, 221184, 14155776, 2148016258, 17184130064, 57990580256], 57996438966, 10, 1⟩
private def completePrices3837 : List Voucher := [chosen3837_0, chosen3837_1, chosen3837_2, chosen3837_3, chosen3837_4, chosen3837_5, chosen3837_6, chosen3837_7, chosen3837_8, chosen3837_9, chosen3837_10, chosen3837_11]
private theorem prices_correct : ∀ v ∈ completePrices3837, v.correct := by
  exact ball_cons refuteExtracddac6eff9ff (ball_cons refuteExtra0fe9ede7b70e (ball_cons refuteExtra75f168a86300 (ball_cons refuteExtra634c53caaa7c (ball_cons refuteExtraa3d3451616c7 (ball_cons refuteExtra18ee95d5b30d (ball_cons refuteExtraf0c60f551144 (ball_cons refuteExtrae1a7b3982a1a (ball_cons refuteExtra3226366c9235 (ball_cons refuteExtra7ebf5264d9e0 (ball_cons refuteExtra7e265b82cbef (ball_cons refuteExtrae53c08613fea (ball_nil))))))))))))
private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 3837)).all
    (fun s => completePrices3837.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 3837)).all
    (fun s => completePrices3837.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root3837 : RootImpossible 14 3837 := by
  apply priced_children (d := 11) completePrices3837 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 3837)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 3837)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root3837
