import GridChildPrices
import Extrad14201e0d382
import Extraebc3ced155dd
import Extra22a80182b9f3
import Extrac67053cc993d
import Extra5e6ed3e387ec
import Extracae8dd83c025
import Extra710671e541ef
import Extra2eb157593967
import Extra3888eea73c0d
import Extra8f36b3fed70e
import Extra085cab83edd2

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def chosen3963_0 : Voucher := ⟨[54, 3456, 16644, 66576, 133152], 224694, 8, 1⟩
private def chosen3963_1 : Voucher := ⟨[3008, 12320768, 788529152, 1090785344, 4363141376, 8726282752, 34905131008, 50465865728], 51266911168, 11, 1⟩
private def chosen3963_2 : Voucher := ⟨[50, 3200, 268502032, 537004064, 838860800], 839068850, 8, 1⟩
private def chosen3963_3 : Voucher := ⟨[31, 1984, 520093696, 1090523201, 4362092804, 8724185608, 17448371216, 33285996544], 33806219231, 11, 1⟩
private def chosen3963_4 : Voucher := ⟨[55, 14417920, 922746880, 1090785281, 4363141124, 17452564496, 34905128992, 59055800320], 59993190455, 11, 1⟩
private def chosen3963_5 : Voucher := ⟨[62, 3968, 1065220, 4260880, 8521760, 16286216], 16510910, 10, 1⟩
private def chosen3963_6 : Voucher := ⟨[47, 3008, 1073745985, 4294983940, 34359871520, 50465899016], 50466061295, 10, 1⟩
private def chosen3963_7 : Voucher := ⟨[3008, 1073745985, 4294983940, 8589967919, 34359871520, 50465865728], 50466061295, 10, 1⟩
private def chosen3963_8 : Voucher := ⟨[51, 3264, 855638016, 1090523201, 17448371216, 55297837088], 55616683251, 10, 1⟩
private def chosen3963_9 : Voucher := ⟨[51, 855638016, 1090523201, 17448373456, 34896742432, 54760833024], 55616683251, 10, 1⟩
private def chosen3963_10 : Voucher := ⟨[55, 1090523137, 5217730564, 17448370192, 34896740384, 59055800320], 59978772535, 10, 1⟩
private def completePrices3963 : List Voucher := [chosen3963_0, chosen3963_1, chosen3963_2, chosen3963_3, chosen3963_4, chosen3963_5, chosen3963_6, chosen3963_7, chosen3963_8, chosen3963_9, chosen3963_10]
private theorem prices_correct : ∀ v ∈ completePrices3963, v.correct := by
  exact ball_cons refuteExtrad14201e0d382 (ball_cons refuteExtraebc3ced155dd (ball_cons refuteExtra22a80182b9f3 (ball_cons refuteExtrac67053cc993d (ball_cons refuteExtra5e6ed3e387ec (ball_cons refuteExtracae8dd83c025 (ball_cons refuteExtra710671e541ef (ball_cons refuteExtra2eb157593967 (ball_cons refuteExtra3888eea73c0d (ball_cons refuteExtra8f36b3fed70e (ball_cons refuteExtra085cab83edd2 (ball_nil)))))))))))
private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 3963)).all
    (fun s => completePrices3963.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 3963)).all
    (fun s => completePrices3963.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root3963 : RootImpossible 14 3963 := by
  apply priced_children (d := 11) completePrices3963 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 3963)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 3963)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root3963
