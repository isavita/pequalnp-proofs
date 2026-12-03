import RowSlice0201

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff00ff00cc00cch8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xff000000cc,5), (0x33000000cc,4), (0xf0000000c0,3), (0xc0c000c000c000c0,4), (0xfa00fa00c800c8,6), (0x5555000000440000,4), (0xaa000000cc,4), (0x7700000044,4), (0xaa00880088,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_ff000000cc_5,⟨f_33000000cc_4,⟨f_f0000000c0_3,⟨f_c0c000c000c000c0_4,⟨f_fa00fa00c800c8_6,⟨f_5555000000440000_4,⟨f_aa000000cc_4,⟨f_7700000044_4,⟨f_aa00880088_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff00ff00cc00cc target 8 :=
  certifiedFloor 0xffff00ff00cc00cc target 0xaeec00ec00c00040 7 true (RootEleven.points 0x51130013000c008c)
    [[0xcc00cc, 0xff000000cc, 0xff00ff00cc00cc, 0xf0f000f000c000c, 0x3333003300000000, 0x5555005500440044]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 6 [], .cut 5 [], .cut 5 [], .cut 7 [], .cut 8 [], .cut 6 [], .cut 9 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff00ff00cc00cch8

lemma f_ffff00ff00cc00cc_8 : LowU true 0xffff00ff00cc00cc target 8 := Rowsffff00ff00cc00cch8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55f0000044c0_6 : LowU true 0x55f0000044c0 target 6 :=
  prove_lowU true false 0x55f0000044c0 target 0x511000000480 [6, 14, 37, 38, 39, 42] [0x44c0000044c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44c0000044c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_51f3000040c0_6 : LowU true 0x51f3000040c0 target 6 :=
  prove_lowU true false 0x51f3000040c0 target 0x511300000080 [6, 14, 37, 38, 39] [0x50f0000040c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_50f0000040c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_50f0000044cc_6 : LowU true 0x50f0000044cc target 6 :=
  prove_lowU true false 0x50f0000044cc target 0x50100000048c [6, 14, 37, 38, 39] [0x50f0000040c0] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_50f0000040c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_55ff00000000_4 : LowU true 0x55ff00000000 target 4 :=
  prove_lowU true false 0x55ff00000000 target 0x511300000000 [34, 35, 37, 38, 39, 42] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
