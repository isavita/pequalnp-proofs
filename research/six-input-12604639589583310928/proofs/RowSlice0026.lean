import RowSlice0025

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsff55f050cc44c040h8

def floors : List (Nat × Nat) := [(0xc040c040,4), (0xc0400000c040,4), (0xcc00c000cc00c000,5), (0xc040c040c040c040,5), (0x5500f0004400c000,6), (0x4444404044444040,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c040c040_4,⟨f_c0400000c040_4,⟨f_cc00c000cc00c000_5,⟨f_c040c040c040c040_5,⟨f_5500f0004400c000_6,⟨f_4444404044444040_5,True.intro⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xff55f050cc44c040 target 8 :=
  certifiedFloor 0xff55f050cc44c040 target 0xae44a04088404040 7 true (RootEleven.points 0x5111501044048000)
    [[0xcc44c040, 0xf0500000c040, 0x55005000440040, 0xf0500000c040000, 0x3311301000000000, 0x5555505044444040]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 2 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsff55f050cc44c040h8

lemma f_ff55f050cc44c040_8 : LowU true 0xff55f050cc44c040 target 8 := Rowsff55f050cc44c040h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7700700044004000_5 : LowU true 0x7700700044004000 target 5 :=
  prove_lowU true false 0x7700700044004000 target 0x5100500044000000 [14, 45, 57, 58, 61] [0x4400400044004000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400400044004000_3⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
