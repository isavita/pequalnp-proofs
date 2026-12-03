import GridChildPrices
import Extra7307e2babf95
import Extra05ec5bb17e4b
import Extradf8b9c05f81e
import Extracb8e8b1da911
import Extraf7c054629edd
import Extra7b93c91b1f6c
import Extra20e0b09d1d5e
import Extra3464931a70b0
import Extra758d94326b2d
import Extra728f7c8eb665
import Extra898c9cba82e7
import Extra596cff242b9b
import Extra7097db8cbda8
import Extra7a4ede4acbf9
import Extraecdad189c2f2
import Extra1021ca75c2d2
import Extraab15261a07ab

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def chosen2045_0 : Voucher := ⟨[50, 524418, 4195344, 13107200], 13110450, 7, 1⟩
private def chosen2045_1 : Voucher := ⟨[208896, 855638016, 1090523200, 2181046400, 17448371200, 54760833024], 55616683200, 9, 1⟩
private def chosen2045_2 : Voucher := ⟨[56, 14680064, 136315400, 272630800, 939524096], 954207800, 8, 1⟩
private def chosen2045_3 : Voucher := ⟨[40, 520, 2560], 2600, 5, 0⟩
private def chosen2045_4 : Voucher := ⟨[51, 208896, 266305, 532610, 4260880, 13435920], 13581555, 9, 1⟩
private def chosen2045_5 : Voucher := ⟨[51, 8322, 66576, 70737, 208896], 212211, 8, 1⟩
private def chosen2045_6 : Voucher := ⟨[50, 532610, 4260880, 4400144, 13107200], 13315250, 8, 1⟩
private def chosen2045_7 : Voucher := ⟨[13107200, 272630784, 306709632, 838860800], 851971200, 7, 1⟩
private def chosen2045_8 : Voucher := ⟨[51, 13369344, 34078850, 272630800, 855900225], 869010675, 9, 1⟩
private def chosen2045_9 : Voucher := ⟨[51, 30146625, 34078850, 272630800, 855638016], 869010675, 9, 1⟩
private def chosen2045_10 : Voucher := ⟨[13369344, 17039475, 34078850, 272630800, 855638016], 869010675, 9, 1⟩
private def chosen2045_11 : Voucher := ⟨[54, 221184, 33562754, 268502032, 335627540, 905969664], 906194358, 9, 1⟩
private def chosen2045_12 : Voucher := ⟨[54, 221184, 14155776, 68174084, 272696336, 906502274], 920350134, 10, 1⟩
private def chosen2045_13 : Voucher := ⟨[14680064, 272630784, 408946176, 939524096], 954207744, 7, 1⟩
private def chosen2045_14 : Voucher := ⟨[58, 33562754, 134455816, 268502032, 973078528], 973319866, 9, 1⟩
private def chosen2045_15 : Voucher := ⟨[221184, 905969664, 2181046400, 17448371200, 58049184000], 58888252800, 9, 1⟩
private def chosen2045_16 : Voucher := ⟨[58, 973078528, 2181038210, 17448305680, 62411244040], 63250108090, 9, 1⟩
private def completePrices2045 : List Voucher := [chosen2045_0, chosen2045_1, chosen2045_2, chosen2045_3, chosen2045_4, chosen2045_5, chosen2045_6, chosen2045_7, chosen2045_8, chosen2045_9, chosen2045_10, chosen2045_11, chosen2045_12, chosen2045_13, chosen2045_14, chosen2045_15, chosen2045_16]
private theorem prices_correct : ∀ v ∈ completePrices2045, v.correct := by
  exact ball_cons refuteExtra7307e2babf95 (ball_cons refuteExtra05ec5bb17e4b (ball_cons refuteExtradf8b9c05f81e (ball_cons refuteExtracb8e8b1da911 (ball_cons refuteExtraf7c054629edd (ball_cons refuteExtra7b93c91b1f6c (ball_cons refuteExtra20e0b09d1d5e (ball_cons refuteExtra3464931a70b0 (ball_cons refuteExtra758d94326b2d (ball_cons refuteExtra728f7c8eb665 (ball_cons refuteExtra898c9cba82e7 (ball_cons refuteExtra596cff242b9b (ball_cons refuteExtra7097db8cbda8 (ball_cons refuteExtra7a4ede4acbf9 (ball_cons refuteExtraecdad189c2f2 (ball_cons refuteExtra1021ca75c2d2 (ball_cons refuteExtraab15261a07ab (ball_nil)))))))))))))))))
private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 2045)).all
    (fun s => completePrices2045.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 2045)).all
    (fun s => completePrices2045.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root2045 : RootImpossible 14 2045 := by
  apply priced_children (d := 11) completePrices2045 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 2045)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 2045)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root2045
