import RowSlice0120

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cc004400h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x445500004400,5), (0xcc004400cc004400,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_445500004400_5,⟨f_cc004400cc004400_5,True.intro⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff5555cc004400 target 8 :=
  certifiedFloor 0xffff5555cc004400 target 0xaeec044488004000 7 true (RootEleven.points 0x5113511144000400)
    [[0xcc004400, 0x555500004400, 0xff005500000000, 0xf0f05050c000400, 0x3333111100000000, 0x5555555544004400]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff5555cc004400h8

lemma f_ffff5555cc004400_8 : LowU true 0xffff5555cc004400 target 8 := Rowsffff5555cc004400h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00440044004400_5 : LowU true 0xcc00440044004400 target 5 :=
  prove_lowU true false 0xcc00440044004400 target 0x4000400044000400 [14, 42, 58, 59, 63] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
