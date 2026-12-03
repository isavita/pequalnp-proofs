import RowSlice0121

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff555544444444h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x445500004444,5), (0xcc00440044004400,5), (0x4444444444444444,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_445500004444_5,⟨f_cc00440044004400_5,⟨f_4444444444444444_5,True.intro⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff555544444444 target 8 :=
  certifiedFloor 0xffff555544444444 target 0x5113511144040404 7 false (RootEleven.points 0xaeec044400404040)
    [[0x44444444, 0x555500004444, 0xff005500440044, 0xf0f050504040404, 0x3333111100000000, 0x5555555544444444]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff555544444444h8

lemma f_ffff555544444444_8 : LowU true 0xffff555544444444 target 8 := Rowsffff555544444444h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0004400c0004400_5 : LowU true 0xc0004400c0004400 target 5 :=
  prove_lowU true false 0xc0004400c0004400 target 0x4000400040000400 [14, 31, 42, 63] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0004400c0c04444_6 : LowU true 0xc0004400c0c04444 target 6 :=
  prove_lowU true true 0xc0004400c0c04444 target 0x8000040080c04040 [2, 10, 30, 46, 62] [0xc0004400c0004400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0004400c0004400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400440044444400_5 : LowU true 0x4400440044444400 target 5 :=
  prove_lowU true false 0x4400440044444400 target 0x4000400044040400 [14, 22, 42, 58] [0x440000004400] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4400440044444444_5 : LowU true 0x4400440044444444 target 5 :=
  prove_lowU true false 0x4400440044444444 target 0x4000400044040404 [6, 14, 22, 42, 58] [0x4400440044444400] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4400440044444400_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_440000004444_3 : LowU true 0x440000004444 target 3 :=
  prove_lowU true false 0x440000004444 target 0x400000000404 [6, 14, 42] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
