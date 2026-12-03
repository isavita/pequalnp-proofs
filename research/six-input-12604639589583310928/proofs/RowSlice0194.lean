import RowSlice0193

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowseeeeeeeec0c0c0c0h8

def floors : List (Nat × Nat) := [(0xcccc0000c0c0,5), (0xc0c0c0c0,4), (0xccccc0c0c0c0,6), (0xccccccccc000c000,6), (0xaa00aa00c000c000,6), (0xc0c0c0c0c0c0c0c0,5), (0x44444444c000c000,6), (0x8888cccc8080c0c0,6), (0x4444cccc4040c0c0,6), (0x6666666600000000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccc0000c0c0_5,⟨f_c0c0c0c0_4,⟨f_ccccc0c0c0c0_6,⟨f_ccccccccc000c000_6,⟨f_aa00aa00c000c000_6,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_44444444c000c000_6,⟨f_8888cccc8080c0c0_6,⟨f_4444cccc4040c0c0_6,⟨f_6666666600000000_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xeeeeeeeec0c0c0c0 target 8 :=
  certifiedFloor 0xeeeeeeeec0c0c0c0 target 0xaeecacec80c04040 7 true (RootEleven.points 0x4002420240008080)
    [[0xc0c0c0c0, 0xeeee0000c0c0, 0xee00ee00c000c0, 0xe0e0e0e00000000, 0x2222222200000000, 0x4444444440404040]] floors [.split [.cut 0 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 4 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 9 [], .cut 5 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowseeeeeeeec0c0c0c0h8

lemma f_eeeeeeeec0c0c0c0_8 : LowU true 0xeeeeeeeec0c0c0c0 target 8 := Rowseeeeeeeec0c0c0c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c0ccc0cc_5 : LowU true 0xc0ccc0cc target 5 :=
  prove_lowU true false 0xc0ccc0cc target 0x400c808c [6, 14, 22, 23, 31] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40004044c000c0cc_6 : LowU true 0x40004044c000c0cc target 6 :=
  prove_lowU true false 0x40004044c000c0cc target 0x400040004000808c [6, 14, 31, 34, 38] [0x40004000c000c000] [4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_40004000c000c000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c00cc00c_4 : LowU true 0xc00cc00c target 4 :=
  prove_lowU true false 0xc00cc00c target 0x400c800c [14, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
