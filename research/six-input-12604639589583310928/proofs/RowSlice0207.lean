import RowSlice0206

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows44ff44ff44cc44cch8

def floors : List (Nat × Nat) := [(0x4477000044440000,6), (0x447700004444,6), (0x33003300cc00cc,5), (0x4444444444444444,5), (0x44ff00004400,6), (0x4400440044444444,5), (0x40c040c0,3), (0x8844cc008844cc,6), (0x44cc40c044cc40c0,6), (0x4400440044004400,4), (0xfa00fa00c800c8,6), (0x44c044c044c044c0,6), (0xff000000cc,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_4477000044440000_6,⟨f_447700004444_6,⟨f_33003300cc00cc_5,⟨f_4444444444444444_5,⟨f_44ff00004400_6,⟨f_4400440044444444_5,⟨f_40c040c0_3,⟨f_8844cc008844cc_6,⟨f_44cc40c044cc40c0_6,⟨f_4400440044004400_4,⟨f_fa00fa00c800c8_6,⟨f_44c044c044c044c0_6,⟨f_ff000000cc_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x44ff44ff44cc44cc target 8 :=
  certifiedFloor 0x44ff44ff44cc44cc target 0x40134013440c048c 7 false (RootEleven.points 0x4ec04ec00c04040)
    [[0x44cc44cc, 0x44ff000044cc, 0x33003300000000, 0xaa00aa00880088, 0xff00ff00cc00cc, 0x40f040f040c040c]] floors [.split [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 8 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 9 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 9 [], .cut 3 [], .cut 3 [], .cut 10 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 11 [], .cut 12 [], .cut 9 [], .cut 11 [], .cut 11 [], .cut 11 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows44ff44ff44cc44cch8

lemma f_44ff44ff44cc44cc_8 : LowU true 0x44ff44ff44cc44cc target 8 := Rows44ff44ff44cc44cch8.result

end SixInput128114
