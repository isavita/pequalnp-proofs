import RowSlice0203

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsccff00ffcccc00cch8

def floors : List (Nat × Nat) := [(0xcc000000cccc0000,5), (0xcccc00c0,5), (0xff000000cc,5), (0xc8c800c8,5), (0xc4c400c4c4c400c4,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cc000000cccc0000_5,⟨f_cccc00c0_5,⟨f_ff000000cc_5,⟨f_c8c800c8_5,⟨f_c4c400c4c4c400c4_6,True.intro⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xccff00ffcccc00cc target 8 :=
  certifiedFloor 0xccff00ffcccc00cc target 0x8cec00ec88c00040 7 true (RootEleven.points 0x40130013440c008c)
    [[0xcccc00cc, 0xff000000cc, 0x33003300000000, 0xff00ff00cc00cc, 0xc0f000f0c0c000c, 0x4455005544440044]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 3 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsccff00ffcccc00cch8

lemma f_ccff00ffcccc00cc_8 : LowU true 0xccff00ffcccc00cc target 8 := Rowsccff00ffcccc00cch8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f00000c000_5 : LowU true 0xf0f00000c000 target 5 :=
  prove_lowU true true 0xf0f00000c000 target 0xa0e000004000 [15, 36, 44, 46] [0xc0f00000c000] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0f00000c000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
