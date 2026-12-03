import GridChildPrices
import CheapCheck17
import CheapCheck18
import LocalFloor2
import LocalFloor5
import LocalFloor7
import LocalFloor8
import LocalFloor9
import LocalFloor10
import LocalFloor11
import LocalFloor12
import LocalFloor13
import LocalFloor14
import LocalFloor15
import LocalFloor16
import LocalFloor17
import SharpFloor18

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def chosenPrice3071_0 : Voucher := ⟨[53, 3392, 4161, 16644, 133152, 217088], 220533, 8, 1⟩
private def chosenPrice3071_1 : Voucher := ⟨[1920, 7864320, 34078848, 68157696, 136315392, 503316480], 511182720, 8, 1⟩
private def chosenPrice3071_2 : Voucher := ⟨[59, 3776, 241664, 15466496, 17043521, 34087042, 136348168, 545392672, 989855744], 1005567739, 11, 1⟩
private def chosenPrice3071_3 : Voucher := ⟨[225280, 14417920, 922746880, 1090785280, 2181570560, 4363141120, 34905128960, 59055800320], 59993190400, 10, 1⟩
private def chosenPrice3071_4 : Voucher := ⟨[3776, 241664, 16781377, 33562811, 134251016, 537004064, 989855744], 990101243, 10, 1⟩
private def chosenPrice3071_5 : Voucher := ⟨[3776, 241664, 16781377, 33562754, 134251067, 537004064, 989855744], 990101243, 10, 1⟩
private def chosenPrice3071_6 : Voucher := ⟨[126976, 8126464, 17045440, 34087040, 68174080, 136348160, 520093696], 528349120, 10, 1⟩
private def chosenPrice3071_7 : Voucher := ⟨[55, 225280, 266305, 536002, 1065220, 8521760, 14417920], 14646775, 10, 1⟩
private def chosenPrice3071_8 : Voucher := ⟨[3520, 14417920, 17043520, 34087040, 68382976, 545392640, 922746880], 937393600, 10, 1⟩
private def chosenPrice3071_9 : Voucher := ⟨[3776, 241664, 32247872, 34087040, 136348160, 545392640, 989855744], 1005567680, 10, 1⟩
private def chosenPrice3071_10 : Voucher := ⟨[55, 3520, 225280, 266305, 532610, 8521760, 14434564], 14646775, 10, 1⟩
private def chosenPrice3071_11 : Voucher := ⟨[3776, 241664, 17043520, 34087040, 136348160, 552470528, 989855744], 1005567680, 10, 1⟩
private def chosenPrice3071_12 : Voucher := ⟨[1984, 126976, 520093696, 1090523200, 4362092800, 8724185600, 33319559296], 33806219200, 10, 1⟩
private def chosenPrice3071_13 : Voucher := ⟨[1984, 126976, 520093696, 1090523200, 2181046400, 8724185600, 33353122048], 33806219200, 10, 1⟩
private def chosenPrice3071_14 : Voucher := ⟨[1984, 126976, 520093696, 1090523200, 2181046400, 4362092800, 33420247552], 33806219200, 10, 1⟩
private def chosenPrice3071_15 : Voucher := ⟨[54, 3456, 221184, 905969664, 2181046402, 4362092804, 58519062560], 58888252854, 10, 1⟩

private def completePrices3071 : List Voucher := [chosenPrice3071_0, chosenPrice3071_1, chosenPrice3071_2, chosenPrice3071_3, chosenPrice3071_4, chosenPrice3071_5, chosenPrice3071_6, chosenPrice3071_7, chosenPrice3071_8, chosenPrice3071_9, chosenPrice3071_10, chosenPrice3071_11, chosenPrice3071_12, chosenPrice3071_13, chosenPrice3071_14, chosenPrice3071_15]

private theorem prices_correct : ∀ v ∈ completePrices3071, v.correct := by
  exact ball_cons cheap17 (ball_cons cheap18 (ball_cons cert_f2 (ball_cons cert_f5 (ball_cons cert_f7 (ball_cons cert_f8 (ball_cons cert_f9 (ball_cons cert_f10 (ball_cons cert_f11 (ball_cons cert_f12 (ball_cons cert_f13 (ball_cons cert_f14 (ball_cons cert_f15 (ball_cons cert_f16 (ball_cons cert_f17 (ball_cons cert_f18 (ball_nil))))))))))))))))

private theorem binary_covered : (kidsLB CELL_FULL compareBits 0 13 (initialWireSet 3071)).all
    (fun s => completePrices3071.any (fun v => v.covers CELL_FULL TARGET_FULL 13 1 s)) = true := by decide +kernel

private theorem unary_covered : (kidsLU CELL_FULL compareBits 0 13 (initialWireSet 3071)).all
    (fun s => completePrices3071.any (fun v => v.covers CELL_FULL TARGET_FULL 13 0 s)) = true := by decide +kernel

theorem root3071 : RootImpossible 14 3071 := by
  apply priced_children (d := 11) completePrices3071 prices_correct (by decide +kernel)
  · change (kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet 3071)).all _ = true
    rw [compareBits_correct]; exact binary_covered
  · change (kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet 3071)).all _ = true
    rw [compareBits_correct]; exact unary_covered

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.root3071
