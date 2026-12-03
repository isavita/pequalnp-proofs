import RowSlice0178

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffff0044444400h8

def floors : List (Nat × Nat) := [(0xee0000004400,5), (0xffff000000000000,5), (0x4444440044444400,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ee0000004400_5,⟨f_ffff000000000000_5,⟨f_4444440044444400_5,True.intro⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffff0044444400 target 8 :=
  certifiedFloor 0xffffff0044444400 target 0xaeecac0000404000 7 true (RootEleven.points 0x5113530044040400)
    [[0x44444400, 0xff0000004400, 0xff000000440000, 0xf0f0f0004040400, 0x3333330000000000, 0x5555550044444400]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffff0044444400h8

lemma f_ffffff0044444400_8 : LowU true 0xffffff0044444400 target 8 := Rowsffffff0044444400h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c044c044_5 : LowU true 0xc044c044 target 5 :=
  prove_lowU true false 0xc044c044 target 0x40048004 [6, 14, 22, 31] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c040c040c040_5 : LowU true 0xc040c040c040 target 5 :=
  prove_lowU true true 0xc040c040c040 target 0x804080404040 [15, 30, 46] [0xc040c040] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c040c040_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_404440444044_4 : LowU true 0x404440444044 target 4 :=
  prove_lowU true true 0x404440444044 target 0x4400404040 [2, 18, 30, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
